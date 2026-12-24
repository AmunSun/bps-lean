module

public import BPS.BounceEstimate
public import BPS.Elliptic

/-! Pass the bounce estimate to the weak Poisson solution. -/

public section

open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
open Weighted SecondOrder


open Filter Flow
open scoped Topology
variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) {f : E → ℝ}

omit [CompleteSpace D] in
theorem compact_veloc_mem (hf : SecondOrder.Test f) (hz : 0 < ∫ x, b.U x) :
    MemLp (veloc f) 2 b.phaseLaw := by
  let μ := law volume b.U
  have : IsProbabilityMeasure μ := Weighted.probability
    (Integrable.of_integral_ne_zero hz.ne') (fun x => (exp_pos _).le) hz
  have hm : Measurable (veloc f) :=
    (((hf.smooth.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd).measurable
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
  have h (x v : E) : veloc f (x,v) = ⟪gradient f x,v⟫ := by rw [inner_gradient_left]; rfl
  simp_rw [h,Real.norm_eq_abs,abs_sq,velocity_square]
  refine ⟨ae_of_all _ fun x => ?_,(b.grad_mem hf hz).integrable_sq⟩
  by_cases hx : gradient f x = 0
  · simp [hx]
  exact Integrable.of_integral_ne_zero ((velocity_square (gradient f x)).trans_ne (by positivity))

@[expose] noncomputable def jumpTest (a : ℝ) (g : Phase E → ℝ) (z : Phase E) :=
  (√(√a))⁻¹ * b.jumpRoot g z

omit [MeasurableSpace E] [BorelSpace E] in
theorem jumpTest_scaled {a : ℝ} (ha : 0 < a) (g : Phase E → ℝ) :
    b.jumpTest a (√a • g) = √(√a) • b.jumpRoot g := by
  ext z
  have h : √(√a) ≠ 0 := by positivity
  simp only [jumpTest,jumpRoot,Pi.smul_apply,smul_eq_mul]
  have he := sq_sqrt (sqrt_nonneg a)
  have hh : (√(√a))⁻¹ * √a = √(√a) := by
    rw [← div_eq_inv_mul,div_eq_iff h,← sq,he]
  linear_combination (√|b.signed z| / 2 * (g (b.turn z) - g z)) * hh

theorem turn_preserving [IsProbabilityMeasure (law volume b.U)] :
    MeasurePreserving b.turn b.phaseLaw b.phaseLaw := by
  have h := MeasurePreserving.id (law volume b.U)
  exact h.skew_product (g := fun x => mirror (b.G x)) b.turn_meas.snd
    (ae_of_all _ fun x => stdGaussian_map (mirror (b.G x)))

theorem jumpTest_meas (a : ℝ) {g : Phase E → ℝ} (hg : Measurable g) :
    Measurable (b.jumpTest a g) := by
  have hc := b.continuous_G
  have ht := b.turn_meas
  unfold jumpTest jumpRoot signed
  fun_prop

theorem scaled_bound {a : ℝ} (hf : SecondOrder.Test f) (ha : 0 < a)
    (hpi : b.Poincare volume a) (hd : 1 ≤ (Fintype.card ι : ℝ)) (hz : 0 < ∫ x, b.U x)
    (hL : MemLp (b.positionL e f) 2 (law volume b.U)) :
    let J := b.jumpTest a (√a • veloc f)
    ∃ hj : MemLp J 2 b.phaseLaw,
      ‖hj.toLp J‖ ≤ Parity.bounce (Fintype.card ι) * ‖hL.toLp _‖ := by
  obtain ⟨h,hb⟩ := b.compact_bounce e hf ha hpi hd hz
  have hj : MemLp (b.jumpTest a (√a • veloc f)) 2 b.phaseLaw := by
    rw [b.jumpTest_scaled ha]
    exact h.const_smul _
  refine ⟨hj,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
  rw [Flow.square,mul_pow,(b.pos_identity hL.coeFn_toLp).2]
  rw [integral_congr_ae (hj.coeFn_toLp.mono fun _ hx => congrArg (· ^ 2) hx)]
  simp_rw [b.jumpTest_scaled ha,Pi.smul_apply,smul_eq_mul,mul_pow,sq_sqrt (sqrt_nonneg a),
    integral_const_mul]
  exact hb


variable [IsProbabilityMeasure (law volume b.U)]

/-- This Fatou step does not require a uniform pointwise bound on the
velocity-dependent rate. Use a common a.e. subsequence before and after
reflection; measure preservation transfers its exceptional set. -/
theorem jumpTest_limit {a : ℝ} {g : ℕ → Phase E → ℝ} {w : b.VelL} {R : ℕ → ℝ} {r : ℝ}
    (hg : ∀ n, MemLp (g n) 2 b.phaseLaw)
    (hw : Tendsto (fun n => (hg n).toLp _) atTop (𝓝 w))
    (hr : Tendsto R atTop (𝓝 r)) (hr' : 0 ≤ r)
    (h : ∀ n, ∃ hJ : MemLp (b.jumpTest a (g n)) 2 b.phaseLaw,
      ‖hJ.toLp _‖ ≤ R n) :
    ∃ hJ : MemLp (b.jumpTest a w) 2 b.phaseLaw, ‖hJ.toLp _‖ ≤ r := by
  obtain ⟨k,hk,he⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have ha : ∀ᵐ z ∂b.phaseLaw, Tendsto (fun i => g (k i) z) atTop (𝓝 (w z)) := by
    filter_upwards [he,ae_all_iff.mpr (fun n => (hg n).coeFn_toLp)] with z hz hn
    exact hz.congr' (Eventually.of_forall fun i => hn (k i))
  have hb : ∀ᵐ z ∂b.phaseLaw, Tendsto (fun i => b.jumpTest a (g (k i)) z) atTop
      (𝓝 (b.jumpTest a w z)) := by
    filter_upwards [ha,b.turn_preserving.quasiMeasurePreserving.ae ha] with z hz ht
    exact ((ht.sub hz).const_mul _).const_mul _
  have hm := (b.jumpTest_meas a (Lp.stronglyMeasurable w).measurable).aestronglyMeasurable
    (μ := b.phaseLaw)
  have hj : eLpNorm (b.jumpTest a w) 2 b.phaseLaw ≤ ENNReal.ofReal r := by
    apply le_of_forall_gt
    intro C hC'
    obtain ⟨A,hC,haC⟩ := exists_between hC'
    refine lt_of_le_of_lt ?_ haC
    have hl := (ENNReal.continuous_ofReal.tendsto r).comp (hr.comp hk.tendsto_atTop)
    refine Lp.eLpNorm_le_of_ae_tendsto ?_
      (fun n => (h (k n)).choose.aestronglyMeasurable) hm hb
    filter_upwards [hl.eventually (gt_mem_nhds hC)] with n hn
    obtain ⟨hs,hs'⟩ := h (k n)
    rw [Lp.norm_toLp] at hs'
    exact le_trans (by
      rw [← ENNReal.ofReal_toReal hs.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hs') hn.le
  have hm' : MemLp (b.jumpTest a w) 2 b.phaseLaw := hj.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm',?_⟩
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hj).trans_eq (ENNReal.toReal_ofReal hr')

/-- The bounce test in CorePairs for any position right-hand side whose
Poisson velocity is a graph limit of compact solutions. -/
theorem poisson_bounce {a : ℝ} (ha : 0 < a) (hpi : b.Poincare volume a)
    (hd : 1 ≤ (Fintype.card ι : ℝ)) (hz : 0 < ∫ x, b.U x)
    (p : b.PosL) (u : ℕ → E → ℝ) (hu : ∀ n, SecondOrder.Test (u n))
    (hL : ∀ n, MemLp (b.positionL e (u n)) 2 (law volume b.U))
    (hlim : Tendsto (fun n => (hL n).toLp _) atTop (𝓝 p))
    (hJ : ∀ n, MemLp (veloc (u n)) 2 b.phaseLaw)
    (hlimJ : Tendsto (fun n => √a • (hJ n).toLp _) atTop (𝓝 (b.poisson a p))) :
    ∃ C : b.VelL, ⇑C =ᵐ[b.phaseLaw] b.jumpTest a (b.poisson a p) ∧
      ‖C‖ ≤ Parity.bounce (Fintype.card ι) * ‖p‖ := by
  let g := fun n => √a • veloc (u n)
  have hg (n) : MemLp (g n) 2 b.phaseLaw := (hJ n).const_smul _
  have hw : Tendsto (fun n => (hg n).toLp _) atTop (𝓝 (b.poisson a p)) := by
    apply hlimJ.congr'
    refine Eventually.of_forall fun n => ?_
    apply Lp.ext
    exact ((Lp.coeFn_smul _ _).trans ((hJ n).coeFn_toLp.const_smul _)).trans
      (hg n).coeFn_toLp.symm
  obtain ⟨hc,hc'⟩ := b.jumpTest_limit hg hw
    (hlim.norm.const_mul (Parity.bounce (Fintype.card ι))) (mul_nonneg (sqrt_nonneg _)
      (norm_nonneg _)) (fun n => b.scaled_bound e (hu n) ha hpi hd hz (hL n))
  exact ⟨hc.toLp _,hc.coeFn_toLp,hc'⟩

end BPS.Blocks
