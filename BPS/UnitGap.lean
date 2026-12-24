module

public import BPS.UnitDense

/-! Poincaré at one, with no spectral hypothesis. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open SecondOrder Weighted Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology
variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {k f : E → ℝ}

variable [IsProbabilityMeasure (law volume b.U)] {a : ℝ}


theorem variance_one (ha : b.α = 1) (hz : 0 < ∫ x, b.U x)
    (hf : ContDiff ℝ 1 f) (hG : Integrable (fun x => ‖gradient f x‖^2) (law volume b.U))
    {p : b.PosL} {c : ℝ} (hp : ⇑p =ᵐ[law volume b.U] fun x => f x - c)
    (hm : (∫ x, p x ∂law volume b.U) = 0) :
    ‖p‖^2 ≤ ∫ x, ‖gradient f x‖^2 ∂law volume b.U := by
  let e := stdOrthonormalBasis ℝ E
  let J := ∫ x, ‖gradient f x‖^2 ∂law volume b.U
  have h : ∀ q ∈ b.posRange e 0, 2*⟪q,p⟫ ≤ ‖q‖^2 + J := by
    rintro q ⟨g,hg,hq⟩
    have he : ⇑q =ᵐ[law volume b.U] b.positionL e g := by simpa using hq
    rw [b.pos_inner he hp,b.green_centered e hg hf hz c]
    have hv := b.compact_veloc_mem hg hz
    have hv' : ⇑(hv.toLp _) =ᵐ[b.phaseLaw] fun z => ⟪gradient g z.1,z.2⟫ :=
      hv.coeFn_toLp.trans (ae_of_all _ fun z => by simp only [inner_gradient_left]; rfl)
    have hi := (b.vel_identity hv').1

    by_cases hi' : Integrable (fun x => ⟪gradient g x,gradient f x⟫) (law volume b.U)
    case neg =>
      rw [integral_undef hi',mul_zero]
      exact add_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    rw [← integral_const_mul,(b.pos_identity he).2]
    refine le_trans ?_ (add_le_add (b.strong_compact e ha hz hg) (le_refl J))
    unfold J
    rw [← integral_add hi hG]
    apply integral_mono (hi'.const_mul _) (hi.add hG)
    intro x
    have h₀ := sq_nonneg ‖gradient g x-gradient f x‖
    rw [norm_sub_sq_real] at h₀
    change 2*⟪gradient g x,gradient f x⟫ ≤ ‖gradient g x‖^2 + ‖gradient f x‖^2
    linarith
  have hc : IsClosed {q : b.PosL | 2*⟪q,p⟫ ≤ ‖q‖^2 + J} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have he := closure_minimal (s := (b.posRange e 0 : Set b.PosL)) (t :=
    {q : b.PosL | 2*⟪q,p⟫ ≤ ‖q‖^2 + J}) (fun q hq => h q hq) hc (b.centered_dense e ha hz hm)
  change 2*⟪p,p⟫ ≤ ‖p‖^2 + J at he
  rw [real_inner_self_eq_norm_sq] at he
  change _ ≤ J
  linarith

omit [IsProbabilityMeasure (law volume b.U)] in
theorem unit_gap (ha : b.α = 1) (hz : 0 < ∫ x, b.U x) : b.Poincare volume 1 := by
  have : IsProbabilityMeasure (law volume b.U) :=
    Weighted.probability (Integrable.of_integral_ne_zero hz.ne') (fun _ => (exp_pos _).le) hz
  intro g G hg hG h₁ h₂
  have he : G = gradient g := funext fun x => (hG x).gradient.symm
  subst G
  have hn (x) : 0 ≤ b.U x := (exp_pos _).le
  have hi (w : E → ℝ) (hw : Integrable (fun x => b.U x * w x)) :
      Integrable w (law volume b.U) := by
    rw [law,integrable_withDensity_iff_integrable_smul' (b.measurable.div_const _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (div_nonneg (hn _) hz.le),smul_eq_mul,div_mul_eq_mul_div]
    exact hw.div_const _
  have hw (w : E → ℝ) : (∫ x, w x ∂law volume b.U) =
      (∫ x, b.U x*w x) / (∫ x, b.U x) := by
    simpa only [setIntegral_univ] using Weighted.weighted_event b.measurable hn hz MeasurableSet.univ w
  have hg₂ : MemLp g 2 (law volume b.U) :=
    (memLp_two_iff_integrable_sq hg.continuous.aestronglyMeasurable).mpr (hi _ h₁)

  let m := ∫ x, g x ∂law volume b.U
  have hp : MemLp (fun x => g x-m) 2 (law volume b.U) := hg₂.sub (memLp_const m)
  have hm : (∫ x, hp.toLp _ x ∂law volume b.U) = 0 := by
    rw [integral_congr_ae hp.coeFn_toLp,integral_sub (hg₂.integrable (by norm_num))
      (integrable_const _)]
    simp [m]
  have h := b.variance_one ha hz hg (hi _ h₂) hp.coeFn_toLp hm
  rw [(b.pos_identity hp.coeFn_toLp).2,hw,hw,div_le_div_iff_of_pos_right hz] at h
  unfold m at h
  rw [hw g] at h
  dsimp only
  rw [one_mul]
  exact h

end BPS.Blocks
