module

public import BPS.Marked
public import BPS.TapeRate
public import BPS.Reading
public import BPS.PathMass
public import BPS.PathRate

/-! Section 5: dimension and accuracy dependence for structured clocks. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace BPS.Denoise
open Parity GeneralRate Blocks

noncomputable def horizon5 (d ε : ℝ) := duration d 1 (cap * exp 4 - 1) ε
noncomputable def loss (ε : ℝ) := 1 + log (1/ε)
noncomputable def scale := √(cap * exp 4 * (113/2))

theorem parameters5 {d ε : ℝ} (hd : 1 ≤ d) (he : 0 < ε) (he' : ε < 1) :
    0 ≤ horizon5 d ε ∧ horizon5 d ε ≤ 960 * √d * loss ε ∧
    Flight.refresh d 1 ≤ 5 * √d ∧ 1 ≤ loss ε := by
  have hm : 0 ≤ exp 4 - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by norm_num))
  have hm' : 0 ≤ cap*exp 4-1 :=
    sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le cap_bounds.1 (by linarith))
  have hl : 1 ≤ loss ε := by simpa [logFactor,loss] using log_lower (M := 0) le_rfl he he'
  have hg := (Flight.endpoints (β := 1) hd hm he he' one_pos le_rfl le_rfl).2.2.2
  rw [one_mul] at hg
  refine ⟨div_nonneg (div_nonneg (le_max_left _ _) (parameters hd).1.le)
    (sqrt_nonneg _),?_,hg,hl⟩
  have hc := covering hm hm' (by rw [add_sub_cancel]) hd one_pos he he'
  rw [div_one] at hc
  refine (le_trans (le_max_left _ _) hc).trans ?_
  have hx : logFactor (exp 4-1) ε = 4 + loss ε := by
    rw [logFactor,loss,add_sub_cancel,log_div (exp_pos _).ne' he.ne',log_exp,one_div,log_inv]
    ring
  rw [hx]
  linarith only [mul_le_mul_of_nonneg_left hl (sqrt_nonneg d)]

theorem work {d ε γ V A N Q : ℝ} (hd : 1 ≤ d) (he : 0 < ε) (he' : ε < 1)
    (hg : γ = Flight.refresh d 1)
    (hv : V ≤ √d) (ha : A ≤ horizon5 d ε * (scale*d))
    (hn : N ≤ 7+4*(1+γ*horizon5 d ε + A + horizon5 d ε*√(2*4/π)*V))
    (hq : Q ≤ 9.2*N) :
    Q ≤ 9.2*(11+3840*(7+scale))*d*√d*loss ε := by
  obtain ⟨ht,ht',hr,hl⟩ := parameters5 hd he he'
  have h₁ : 1 ≤ √d := by rw [le_sqrt zero_le_one (by linarith)]; linarith
  have h₂ : √d ≤ d := by rw [sqrt_le_left (by linarith)]; nlinarith
  have hs : √(2*4/π) ≤ 2 := by
    rw [sqrt_le_left (by norm_num),div_le_iff₀ pi_pos]
    linarith [pi_gt_three]
  have h₃ := (mul_le_mul_of_nonneg_left hv (sqrt_nonneg (2*4/π))).trans
    (mul_le_mul hs h₂ (sqrt_nonneg _) (by norm_num))
  have h₄ := hr.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  have h₅ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hd h₁) hl
  have hc : 0 ≤ scale := sqrt_nonneg _
  subst γ
  linarith only [mul_le_mul_of_nonneg_left h₄ ht,mul_le_mul_of_nonneg_left h₃ ht,
    h₅,ha,hn,hq,mul_le_mul_of_nonneg_right ht' (show 0 ≤ (7+scale)*d by
      exact mul_nonneg (by positivity) (by linarith))]

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D}
    {ρ : Measure E} [IsProbabilityMeasure ρ] {γ d ε : ℝ}

theorem trace_rate (c : b.Initial ρ γ) (hd : 1 ≤ d)
    (hw : (∫ x, (ρ.rnDeriv (Weighted.law volume b.U) x).toReal ∂ρ) ≤ cap * exp 4)
    {f : Phase E → ℝ} (hf : Measurable f) (hi : Integrable (fun z => f z^2) b.phaseLaw)
    (hm : (∫ z, f z^2 ∂b.phaseLaw) ≤ 113*d^2/2) (t : ℝ) :
    (∫ w, f (c.read t w) ∂tape ρ (stdGaussian E) c.positive) ≤ scale*d := by
  have hcap : 0 ≤ cap := by linarith [cap_bounds.1]
  have hl := mul_le_mul hw hm (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  refine (c.mean_rate t hf hi).trans ((sqrt_le_sqrt hl).trans_eq ?_)
  rw [show cap*exp 4*(113*d^2/2) = cap*exp 4*(113/2)*d^2 by ring,
    sqrt_mul (by positivity),sqrt_sq (by linarith : 0 ≤ d)]
  rfl

end BPS.Denoise
