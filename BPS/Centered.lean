module

public import BPS.Output
public import BPS.Radial

/-! Centered event tests: second moments, a signed bound and the acceptance margin. -/

public section

open MeasureTheory
namespace BPS.Centered

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- §E.6: centered identity for any measurable event indicator I. The inputs a, u are ν(p), π(A). -/
theorem second_moment {p I : Ω → ℝ} {a u ξ : ℝ}
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hi : ∀ x, I x ^ 2 = I x)
    (h1 : Integrable p μ) (h2 : Integrable (fun x => p x * I x) μ)
    (h3 : Integrable (fun x => (p x*(I x-u-ξ))^2) μ)
    (ha : (∫ x, p x ∂μ) = a) (hu : (∫ x, p x*I x ∂μ) = a*u) :
    (∫ x, (p x*(I x-u-ξ))^2 ∂μ) ≤ a*(1/4+ξ^2) := by
  have hb : (∫ x, (p x*(I x-u-ξ))^2 ∂μ) ≤
      ∫ x, (1-2*u-2*ξ)*(p x*I x)+(u+ξ)^2*p x ∂μ := by
    apply integral_mono h3 ((h2.const_mul _).add (h1.const_mul _))
    intro x
    dsimp
    rw [mul_pow]
    have hh : p x^2 ≤ p x := by nlinarith [(hp x).1, (hp x).2]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (I x-u-ξ)),
      congrArg (fun q => p x*q) (hi x)]
  rw [integral_add (h2.const_mul _) (h1.const_mul _), integral_const_mul,
    integral_const_mul, ha, hu] at hb
  have h0 : 0 ≤ a := ha ▸ integral_nonneg (μ := μ) (fun x => (hp x).1)
  linarith only [hb, mul_nonneg h0 (sq_nonneg (u-1/2))]

/-- Young's inequality applied to the centered test. Z = p (I-u-ξ).
    The same argument accepts either variance estimate in Proposition E.6. -/
theorem signed {ψ Z : Ω → ℝ} {a ξ V : ℝ} (ha : 0 < a) (hV : 0 < V) (he : 0 < ξ)
    (hψ : Integrable ψ μ) (hZ : Integrable Z μ)
    (hi : Integrable (fun x => ψ x^2) μ) (hj : Integrable (fun x => Z x^2) μ)
    (hk : Integrable (fun x => ψ x * Z x) μ)
    (hc : (∫ x, ψ x ∂μ) = 0) (hz : (∫ x, Z x ∂μ) = -a*ξ)
    (hv : (∫ x, Z x^2 ∂μ) ≤ a^2*(V+ξ^2))
    (hL : (∫ x, ψ x^2 ∂μ)*V ≤ ξ^2) :
    (∫ x, Z x ∂μ) + (∫ x, ψ x*Z x ∂μ) ≤ 0 := by
  have h : (∫ x, 2*a*V*ξ*(ψ x*Z x) + (2*a^2*V*ξ^2)*ψ x ∂μ) ≤
      ∫ x, (a*V)^2 * ψ x^2 + ξ^2 * Z x^2 + 2*a*ξ^3 * Z x + a^2*ξ^4 ∂μ := by
    apply integral_mono ((hk.const_mul _).add (hψ.const_mul _))
      ((((hi.const_mul _).add (hj.const_mul _)).add (hZ.const_mul _)).add (integrable_const _))
    intro x
    dsimp
    linarith only [sq_nonneg (a*V*ψ x-ξ*(Z x+a*ξ))]
  erw [integral_add (hk.const_mul _) (hψ.const_mul _),
    integral_add (((hi.const_mul ((a*V)^2)).add (hj.const_mul (ξ^2))).add (hZ.const_mul (2*a*ξ^3))) (integrable_const (a^2*ξ^4)),
    integral_add ((hi.const_mul ((a*V)^2)).add (hj.const_mul (ξ^2))) (hZ.const_mul (2*a*ξ^3)),
    integral_add (hi.const_mul _) (hj.const_mul _)] at h
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hz, hc] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*a*V*ξ by positivity)
  rw [hz]
  linarith only [h, mul_le_mul_of_nonneg_left hv (sq_nonneg ξ),
    mul_le_mul_of_nonneg_left hL (show 0 ≤ a^2*V by positivity)]

/-- §E.6: squared acceptance margin. V can be the minimum of the two certified bounds. -/
theorem acceptance {e t B V : ℝ} (he : e^2 ≤ 1/4) (hb : 1 ≤ B)
    (hv : B/4 + e^2*(B-1) ≤ V) (ht : t^2*V ≤ e^2*(B-1)) :
    t^2 ≤ 1/2 ∧ 0 < 1+t := by
  have h : 0 < V := by nlinarith
  have hl : t^2 ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ h
    nlinarith
  exact ⟨hl, by nlinarith⟩

end BPS.Centered
