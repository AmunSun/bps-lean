module

public import BPS.Output
public import BPS.Cost

/-! A conditional sampling guarantee from mass, dissipation and single-trial cost bounds. -/

public section

open MeasureTheory Set Real
namespace BPS.Certificate

/-- Legacy conditional certificate with the longer horizon. Time in the
    dissipation hypothesis is measured in units of 1/√a.
    μ = ideal proposal, ν = terminal law. N is the one-trial cost.
    Γ bounds the mean load per unit time over a covering horizon T₀ ≥ T.
    U, S and Z are the smooth, residual-only and target masses. -/
theorem sample {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p ψ : Ω → ℝ} {H D : ℝ → ℝ}
    {b Z S U Δ a β d r y A K T T₀ M ε L G J Γ N c : ℝ}
    (h0 : 0 ≤ b) (h1 : b ≤ 1/2) (hz : 0 < Z) (hu : 0 < U)
    (hf : U ≤ exp Δ * S)
    (hs : S/Z ≤ 1 + b * exp (b^2/2) * Mass.scaledCDF b)
    (hp : Measurable p) (hb : ∀ x, p x ∈ Icc (0:ℝ) 1)
    (ha : (∫ x, p x ∂μ) = Z/U)
    (hr : 0 < r) (hr' : 2*r^2 < 1) (hy : 2*r < y)
    (hrate : r*(K^2+y+A^2/y) ≤ 1)
    (hc : ContinuousOn H (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt H (D t) t)
    (hform : ∀ t, 0 < t → ∃ Zx X Y B W : ℝ, W^2 ≤ Zx^2 ∧
      r*Zx^2-2*r^3*W^2+y*X^2+(y-2*r)*Y^2+B^2
      -2*r*Zx*(A*X+K*B)-2*r*(y-2*r)*W*Y ≤ -D t-2*r*H t)
    (hM : 0 ≤ M) (hinit : 2*H 0 ≤ (1+2*r^2)*M)
    (hi : Integrable ψ μ) (hi2 : Integrable (fun x => ψ x ^ 2) μ)
    (hdens : Output.ErrorDensity μ ν ψ)
    (hend : (1-2*r^2)*(∫ x, ψ x^2 ∂μ) ≤ 2*H (√a*T))
    (he : 0 < ε) (he' : ε ≤ 1/2) (ht : 0 ≤ T)
    (htime : max 0 (log ((2*exp Δ)*√((1+2*r^2)*M/(1-2*r^2))/(2*ε))) / r ≤ √a*T)
    (hdim : 1 ≤ d) (hgap : 0 < a) (hβ : a ≤ β)
    (hl : 1 ≤ L) (hg : 0 ≤ G) (hj : 0 ≤ J)
    (hcover : T ≤ T₀) (ht' : T₀ ≤ G*√(d/a)*L) (hΓ : Γ ≤ J*√(β*d))
    (hn : N ≤ c*(1+T₀*Γ)) (hcost : 0 ≤ c) :
    let P := ∫ x, p x ∂ν
    0 < P ∧ 1/P ≤ 4*exp Δ ∧
    (∀ E : Set Ω, MeasurableSet E →
      |(∫ x in E, p x ∂μ)/(∫ x, p x ∂μ) - (∫ x in E, p x ∂ν)/P| ≤ ε) ∧
    HasSum (fun n : ℕ => (1-P)^n * N) (N/P) ∧
    N/P ≤ 4*exp Δ*c*(1+G*J)*d*√(β/a)*L := by
  have hacc := Mass.acceptance h0 h1 hz hu hf hs
  rw [← ha] at hacc
  have hpos : 0 < 1-2*r^2 := by linarith
  have hsq := sq_sqrt (integral_nonneg (μ := μ) fun x => sq_nonneg (ψ x))
  have hfinal := hend
  rw [← hsq] at hfinal
  have h := Decay.parity hr hy (show 0 ≤ √a*T by positivity)
    hrate hc hd hform hinit hfinal
  rw [hsq] at h
  have hm : 0 ≤ (1+2*r^2)*M/(1-2*r^2) := by positivity
  have hL : (∫ x, ψ x^2 ∂μ) ≤
      (√((1+2*r^2)*M/(1-2*r^2)) * exp (-(r*(√a*T))))^2 := by
    rw [mul_pow, sq_sqrt hm, ← exp_nat_mul, div_mul_eq_mul_div, le_div_iff₀ hpos]
    push_cast
    rw [show 2 * -(r*(√a*T)) = -(2*r*(√a*T)) by ring]
    linarith only [h]
  obtain ⟨hsucc,htries,herr⟩ := Output.one_draw hr (by positivity)
    (sqrt_nonneg _) he he' htime hi hi2 hdens hL hp hb hacc
  have hle : (∫ x, p x ∂ν) ≤ 1 := by
    simpa using integral_mono (Rejection.integrable01 (μ := ν) hp hb)
      (integrable_const (1:ℝ)) (fun x => (hb x).2)
  have hp' : 1/(2*(2*exp Δ)) ≤ ∫ x, p x ∂ν := by
    rw [div_le_iff₀ (by positivity : 0 < 2*(2*exp Δ))]
    rw [div_le_iff₀ hsucc] at htries
    linarith
  refine ⟨hsucc, by linarith, herr, Rejection.restart hsucc hle N, ?_⟩
  have hq := Cost.queries hdim hgap hβ hl hg hj (ht.trans hcover) ht' hΓ hn hcost (by positivity) hp'
  linarith only [hq]

end BPS.Certificate
