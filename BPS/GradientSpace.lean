module

public import BPS.PhaseFlow
public import BPS.Gap

/-! The graph of the centered transport derivative and its Poincaré bound. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Flow Weighted

noncomputable abbrev PosL := Space (law volume b.U)
noncomputable abbrev VelL := Space b.phaseLaw

variable [IsProbabilityMeasure (law volume b.U)]

/-- Centered continuously differentiable functions paired with their velocity derivatives.
Both entries are L² classes, so the graph is independent of representatives. -/
@[expose] noncomputable def testPairs : Submodule ℝ (b.PosL × b.VelL) where
  carrier := {p | (∫ x, p.1 x ∂law volume b.U) = 0 ∧
    ∃ (f : E → ℝ) (G : E → E), ContDiff ℝ 1 f ∧ (∀ x, HasGradientAt f (G x) x) ∧
      ⇑p.1 =ᵐ[law volume b.U] f ∧ ⇑p.2 =ᵐ[b.phaseLaw] fun z => ⟪G z.1,z.2⟫}
  zero_mem' := by
    refine ⟨?_,fun _ => 0,fun _ => 0,contDiff_const,fun _ => hasGradientAt_const _ _,Lp.coeFn_zero _ _ _,?_⟩
    · simp
    simp only [inner_zero_left]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro p q ⟨hp,f,F,hfc,hf,he,hu⟩ ⟨hq,g,G,hgc,hg,hd,hv⟩
    refine ⟨?_,f+g,F+G,hfc.add hgc,?_,?_,?_⟩
    · change (∫ x, (p.1+q.1) x ∂law volume b.U) = 0
      erw [integral_congr_ae (Lp.coeFn_add _ _),integral_add
        ((Lp.memLp p.1).integrable (by norm_num)) ((Lp.memLp q.1).integrable (by norm_num)),hp,hq,add_zero]

    · intro x
      rw [hasGradientAt_iff_hasFDerivAt,Pi.add_apply,map_add]
      exact (hf x).hasFDerivAt.add (hg x).hasFDerivAt
    · exact (Lp.coeFn_add _ _).trans (he.add hd)
    · filter_upwards [Lp.coeFn_add p.2 q.2,hu,hv] with z hz hz' hz''
      simp only [Prod.snd_add,Pi.add_apply,hz,hz',hz'',inner_add_left]
  smul_mem' := by
    rintro a p ⟨hp,f,G,hfc,hg,he,hu⟩
    refine ⟨?_,a • f,a • G,contDiff_const.smul hfc,?_,?_,?_⟩
    · change (∫ x, (a • p.1) x ∂law volume b.U) = 0
      rw [integral_congr_ae (Lp.coeFn_smul _ _)]
      simp only [Pi.smul_apply,integral_smul,hp,smul_zero]
    · intro x
      rw [hasGradientAt_iff_hasFDerivAt,Pi.smul_apply,map_smul]
      exact (hg x).hasFDerivAt.const_smul a
    · exact (Lp.coeFn_smul _ _).trans (he.const_smul a)
    · filter_upwards [Lp.coeFn_smul a p.2,hu] with z hz hz'
      change (a • p.2) z = _
      simp only [Pi.smul_apply,hz,hz',smul_eq_mul,real_inner_smul_left]

omit [IsProbabilityMeasure (law volume b.U)] in
theorem raw_integrable (hz : 0 < ∫ x, b.U x) {f : E → ℝ}
    (hf : Integrable f (law volume b.U)) : Integrable (fun x => b.U x*f x) := by
  have hu (x) : 0 ≤ b.U x := (exp_pos _).le
  rw [law,integrable_withDensity_iff_integrable_smul' (b.measurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hf
  have h' := hf.mul_const (∫ x, b.U x)
  simpa only [ENNReal.toReal_ofReal (div_nonneg (hu _) hz.le),smul_eq_mul,div_mul_eq_mul_div,
    div_mul_cancel₀ _ hz.ne'] using h'

omit [IsProbabilityMeasure (law volume b.U)] [CompleteSpace D] in
theorem velocity_square (v : E) : (∫ x, ⟪v,x⟫^2 ∂stdGaussian E) = ‖v‖^2 := by
  have hv := variance_dual_stdGaussian (innerSL ℝ v)
  rw [variance_eq_integral (by fun_prop),integral_strongDual_stdGaussian,innerSL_apply_norm] at hv
  simpa [innerSL_apply_apply] using hv


omit [CompleteSpace D] [IsProbabilityMeasure (law volume b.U)] in
theorem pos_identity {w : b.PosL} {f : E → ℝ} (hf : ⇑w =ᵐ[law volume b.U] f) :
    Integrable (fun x => f x ^ 2) (law volume b.U) ∧
    ‖w‖^2 = ∫ x, f x ^ 2 ∂law volume b.U := by
  have hi : MemLp f 2 (law volume b.U) := (Lp.memLp w).ae_eq hf
  refine ⟨(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi,?_⟩
  rw [Flow.square]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  exact congrArg (fun z : ℝ => z^2) hx

omit [CompleteSpace D] in
theorem vel_identity {w : b.VelL} {G : E → E}
    (hj : ⇑w =ᵐ[b.phaseLaw] fun z => ⟪G z.1,z.2⟫) :
    Integrable (fun x => ‖G x‖^2) (law volume b.U) ∧
    ‖w‖^2 = ∫ x, ‖G x‖^2 ∂law volume b.U := by
  have hi : MemLp (fun z => ⟪G z.1,z.2⟫) 2 b.phaseLaw := (Lp.memLp w).ae_eq hj
  have hu := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  constructor
  · simpa only [velocity_square] using hu.integral_prod_left
  rw [Flow.square]
  refine Eq.trans ?_ ((integral_prod _ hu).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hj] with z hz
    exact congrArg (fun t : ℝ => t^2) hz
  exact integral_congr_ae (ae_of_all _ fun x => velocity_square (G x))

theorem test_gap {a : ℝ} (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (p : b.testPairs) : √a * ‖p.val.1‖ ≤ ‖p.val.2‖ := by
  obtain ⟨h0,f,G,hc,hg,hf,hj⟩ := p.property
  obtain ⟨hi,hl⟩ := b.pos_identity hf
  obtain ⟨hv,hr⟩ := b.vel_identity hj
  have hw (w : E → ℝ) : (∫ x, w x ∂law volume b.U) =
      (∫ x, b.U x * w x) / (∫ x, b.U x) := by
    simpa only [setIntegral_univ] using Weighted.weighted_event b.measurable
      (fun _ => (exp_pos _).le) hz MeasurableSet.univ w

  rw [integral_congr_ae hf,hw] at h0
  have hg' := hpi f G hc hg (b.raw_integrable hz hi) (b.raw_integrable hz hv)
  simp only [h0,sub_zero] at hg'
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,sq_sqrt ha.le,hl,hr,hw,hw,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hg' hz.le

end BPS.Blocks
