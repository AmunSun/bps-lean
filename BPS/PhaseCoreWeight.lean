module

public import BPS.PhaseCoreFree
public import BPS.PositionBound

/-! Compact multipliers between the free and invariant L² spaces, including
the pointwise formula for their Hilbert adjoints. -/

public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

open Flow Weighted

@[expose] noncomputable def phaseWeight (z : Phase E) : ℝ :=
  b.U z.1 / (∫ x, b.U x)

theorem phaseWeight_c1 : ContDiff ℝ 1 b.phaseWeight :=
  (b.potential_c1.neg.exp.comp contDiff_fst).div_const _

theorem phaseLaw_weight : b.phaseLaw = (freeLaw E).withDensity
    (fun z => ENNReal.ofReal (b.phaseWeight z)) := by
  unfold phaseLaw law phaseWeight freeLaw
  exact prod_withDensity_left
    ((b.potential_c1.neg.exp.continuous.measurable.div_const _).ennreal_ofReal)

variable {b} (hz : 0 < ∫ x, b.U x)
include hz

omit [CompleteSpace D] in
theorem weight_pos (z : Phase E) : 0 < b.phaseWeight z :=
  div_pos (Real.exp_pos _) hz

theorem phase_ae {f g : Phase E → ℝ} : f =ᵐ[b.phaseLaw] g ↔ f =ᵐ[freeLaw E] g := by
  rw [b.phaseLaw_weight]
  exact withDensity_ae_eq b.phaseWeight_c1.continuous.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (weight_pos hz z)).ne')

theorem phase_integrable (f : Phase E → ℝ) :
    Integrable f b.phaseLaw ↔ Integrable (fun z => f z * b.phaseWeight z) (freeLaw E) := by
  rw [b.phaseLaw_weight,integrable_withDensity_iff
    b.phaseWeight_c1.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_pos hz _).le]

theorem phase_integral (f : Phase E → ℝ) :
    (∫ z, f z ∂b.phaseLaw) = ∫ z, b.phaseWeight z * f z ∂freeLaw E := by
  rw [b.phaseLaw_weight,integral_withDensity_eq_integral_toReal_smul
    b.phaseWeight_c1.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_pos hz _).le,smul_eq_mul]

open ContinuousLinearMap in
theorem cross_exists {w : Phase E → ℝ} (hw : Continuous w) (hk : HasCompactSupport w) :
    ∃ A : FreeL E →L[ℝ] b.VelL,
      (∀ x : FreeL E, ⇑(A x) =ᵐ[freeLaw E] fun z => w z * x z) ∧
      (∀ y : b.VelL, ⇑(adjoint A y) =ᵐ[freeLaw E] fun z => b.phaseWeight z * w z * y z) := by
  have hr := b.phaseWeight_c1.continuous
  have hkw : HasCompactSupport (fun z => w z ^ 2 * b.phaseWeight z) := by
    simpa only [sq,Pi.mul_def] using (hk.mul_right (f' := w)).mul_right (f' := b.phaseWeight)
  obtain ⟨C,hC⟩ := hkw.exists_bound_of_continuous ((hw.pow 2).mul hr)
  have hc (z : Phase E) : w z ^ 2 * b.phaseWeight z ≤ |C| :=
    (Real.le_norm_self _).trans ((hC z).trans (le_abs_self _))
  have hi (x : FreeL E) : Integrable (fun z => (w z*x z)^2 * b.phaseWeight z) (freeLaw E) := by
    apply ((Lp.memLp x).integrable_sq.const_mul |C|).mono'
      (((hw.aestronglyMeasurable.mul (Lp.memLp x).aestronglyMeasurable).pow 2).mul
        hr.aestronglyMeasurable)
    refine ae_of_all _ fun z => ?_
    simp only [Pi.mul_apply,Pi.pow_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (weight_pos hz _).le)]
    convert mul_le_mul_of_nonneg_right (hc z) (sq_nonneg (x z)) using 1
    ring
  have ha (x : FreeL E) : MemLp (fun z => w z * x z) 2 b.phaseLaw := by
    have hm : AEStronglyMeasurable (fun z => w z * x z) b.phaseLaw := by
      rw [b.phaseLaw_weight]
      exact (hw.aestronglyMeasurable.mul (Lp.memLp x).aestronglyMeasurable).mono_ac
        (withDensity_absolutelyContinuous _ _)
    exact (memLp_two_iff_integrable_sq hm).mpr ((phase_integrable hz _).mpr (hi x))
  let A : FreeL E →ₗ[ℝ] b.VelL :=
    { toFun := fun x => (ha x).toLp _
      map_add' := by
        intro x y
        apply Lp.ext
        apply (phase_ae hz).mpr
        filter_upwards [(phase_ae hz).mp (ha (x+y)).coeFn_toLp,
          (phase_ae hz).mp (Lp.coeFn_add ((ha x).toLp _) ((ha y).toLp _)),
          (phase_ae hz).mp (ha x).coeFn_toLp,(phase_ae hz).mp (ha y).coeFn_toLp,
          Lp.coeFn_add x y] with z h1 h2 h3 h4 h5
        rw [h1,h2,Pi.add_apply,h3,h4,h5,Pi.add_apply,mul_add]
      map_smul' := by
        intro r x
        apply Lp.ext
        apply (phase_ae hz).mpr
        filter_upwards [(phase_ae hz).mp (ha (r • x)).coeFn_toLp,
          (phase_ae hz).mp (Lp.coeFn_smul r ((ha x).toLp _)),(phase_ae hz).mp (ha x).coeFn_toLp,
          Lp.coeFn_smul r x] with z h1 h2 h3 h4
        simp only [RingHom.id_apply,h1,h2,Pi.smul_apply,h3,h4,smul_eq_mul]
        ring }
  have he (x : FreeL E) : ⇑(A x) =ᵐ[freeLaw E] fun z => w z*x z :=
    (phase_ae hz).mp (ha x).coeFn_toLp
  have hb (x : FreeL E) : ‖A x‖ ≤ Real.sqrt |C| * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [square,phase_integral hz,mul_pow,Real.sq_sqrt (abs_nonneg C),square,← integral_const_mul]
    apply integral_mono_ae _ ((Lp.memLp x).integrable_sq.const_mul _)
    · filter_upwards [he x] with z hez
      rw [hez]
      convert mul_le_mul_of_nonneg_right (hc z) (sq_nonneg (x z)) using 1
      ring
    apply (hi x).congr
    filter_upwards [he x] with z hez
    rw [hez,mul_comm]
  refine ⟨A.mkContinuous _ hb,he,fun y => ?_⟩
  let q := fun z => b.phaseWeight z * w z * y z
  have hy := (Lp.memLp y).aestronglyMeasurable
  have hmy : AEStronglyMeasurable (⇑y) (freeLaw E) :=
    ⟨hy.mk _,hy.stronglyMeasurable_mk,(phase_ae hz).mp hy.ae_eq_mk⟩
  have hyi := (phase_integrable hz _).mp (Lp.memLp y).integrable_sq
  have hq : MemLp q 2 (freeLaw E) := by
    apply (memLp_two_iff_integrable_sq ((hr.mul hw).aestronglyMeasurable.mul hmy)).mpr
    apply (hyi.const_mul |C|).mono' (((hr.mul hw).aestronglyMeasurable.mul hmy).pow 2)
    refine ae_of_all _ fun z => ?_
    simp only [Pi.mul_apply,Pi.pow_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    convert mul_le_mul_of_nonneg_right (hc z)
      (mul_nonneg (sq_nonneg (y z)) (weight_pos hz z).le) using 1
    ring
  have hq' : adjoint (A.mkContinuous _ hb) y = hq.toLp _ := by
    apply ext_inner_right ℝ
    intro x
    rw [adjoint_inner_left,L2.inner_def,L2.inner_def,phase_integral hz]
    apply integral_congr_ae
    filter_upwards [he x,hq.coeFn_toLp] with z hz₁ hz₂
    change b.phaseWeight z * ⟪y z,A x z⟫ = _
    rw [hz₁,hz₂,Real.inner_apply,Real.inner_apply]
    unfold q
    ring
  rw [hq']
  exact hq.coeFn_toLp

end BPS.Blocks
