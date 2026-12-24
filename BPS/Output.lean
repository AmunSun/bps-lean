module

public import BPS.Decay
public import BPS.Rejection

/-! From an integrated density error to event probabilities after terminal rejection. -/

public section

open MeasureTheory Set Real
namespace BPS.Output

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- ν has density 1 + ψ with respect to μ, stated on measurable events. -/
@[expose] def ErrorDensity (μ ν : Measure Ω) (ψ : Ω → ℝ) : Prop :=
  ∀ A : Set Ω, MeasurableSet A → μ.real A - ν.real A = -(∫ x in A, ψ x ∂μ)

theorem l2_tv {ψ : Ω → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hi : Integrable ψ μ) (hi2 : Integrable (fun x => ψ x ^ 2) μ)
    (hd : ErrorDensity μ ν ψ) (hb : (∫ x, ψ x ^ 2 ∂μ) ≤ s^2) :
    Rejection.TVle μ ν (s / 2) := by
  let m := ∫ x, |ψ x| ∂μ
  have hm : m ≤ s := by
    have hz : (∫ x, 2*m*|ψ x| - m^2 ∂μ) ≤ ∫ x, ψ x ^ 2 ∂μ := by
      apply integral_mono ((hi.abs.const_mul _).sub (integrable_const _)) hi2
      intro x
      dsimp
      nlinarith [sq_nonneg (|ψ x| - m), sq_abs (ψ x)]
    rw [integral_sub (hi.abs.const_mul _) (integrable_const _), integral_const_mul,
      integral_const] at hz
    simp only [probReal_univ, one_smul] at hz
    change 2*m*m - m^2 ≤ _ at hz
    nlinarith
  have hz := hd univ MeasurableSet.univ
  simp at hz
  intro A hA
  have hc : (∫ x in Aᶜ, ψ x ∂μ) = -(∫ x in A, ψ x ∂μ) := by
    linarith [integral_add_compl hA hi]
  have h (B : Set Ω) : |∫ x in B, ψ x ∂μ| ≤ ∫ x in B, |ψ x| ∂μ :=
    abs_integral_le_integral_abs
  have h' := h Aᶜ
  rw [hc, abs_neg] at h'
  rw [hd _ hA, abs_neg]
  unfold m at hm
  linarith only [hm, h A, h', integral_add_compl hA hi.abs]

/-- Warm start transfer for density ratios r=dρ/dπ and w=dπ/dμ.
  Both second moments are written as first moments under ρ. -/
theorem warm {ρ : Measure Ω} {r w : Ω → ℝ} {C M : ℝ}
    (hc : 0 ≤ C) (hr : ∀ x, 0 ≤ r x) (hw : ∀ x, w x ≤ C)
    (hi : Integrable r ρ) (hj : Integrable (fun x => w x*r x) ρ)
    (hb : (∫ x, r x ∂ρ) ≤ 1+M) :
    (∫ x, w x*r x ∂ρ) - 1 ≤ C*(1+M)-1 := by
  have h := integral_mono hj (hi.const_mul C) (fun x => mul_le_mul_of_nonneg_right (hw x) (hr x))
  rw [integral_const_mul] at h
  linarith [mul_le_mul_of_nonneg_left hb hc]

/-- Legacy horizon with Proposition A.3. B = Aᵣ√Mη and k = r√a.
The finite-time L² bound is supplied by the dynamics. -/
theorem one_draw {ψ p : Ω → ℝ} {B k T C ε : ℝ}
    (hk : 0 < k) (hc : 0 < C) (hB : 0 ≤ B) (he : 0 < ε) (he' : ε ≤ 1/2)
    (ht : max 0 (log (C*B/(2*ε))) / k ≤ T)
    (hi : Integrable ψ μ) (hi2 : Integrable (fun x => ψ x ^ 2) μ)
    (hd : ErrorDensity μ ν ψ)
    (hL : (∫ x, ψ x ^ 2 ∂μ) ≤ (B * exp (-(k*T)))^2)
    (hp : Measurable p) (hb : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (ha : 1/C ≤ ∫ x, p x ∂μ) :
    0 < (∫ x, p x ∂ν) ∧ 1/(∫ x, p x ∂ν) ≤ 2*C ∧
    ∀ A : Set Ω, MeasurableSet A →
      |(∫ x in A, p x ∂μ)/(∫ x, p x ∂μ) -
       (∫ x in A, p x ∂ν)/(∫ x, p x ∂ν)| ≤ ε := by
  have h := Decay.horizon hk (show 0 < 2*ε by positivity) ht
  have hu : C * (B * exp (-(k*T))/2) ≤ ε := by linarith
  have ht' := l2_tv (by positivity : 0 ≤ B * exp (-(k*T))) hi hi2 hd hL
  have hδ : B * exp (-(k*T))/2 ≤ 1/(2*C) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨h1,h2,h3⟩ := Rejection.accepted hc hδ ht' hp hb ha
  exact ⟨h1,h2,fun A hm => (h3 A hm).trans hu⟩

end BPS.Output
