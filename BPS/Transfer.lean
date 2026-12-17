module

public import BPS.Output

/-! Transferring second moments and applying terminal rejection to a supplied sampler. -/

public section

open MeasureTheory Set Real
namespace BPS.Transfer

variable {Ω : Type*} [MeasurableSpace Ω]

/-- D.2: second Rényi moments in density coordinates, with
    r = dρ/dπ and w = dπ/dμ (μ is the proposal). -/
theorem renyi_two {ρ : Measure Ω} {r w : Ω → ℝ} {C Δ : ℝ}
    (hc : 0 < C) (hr : ∀ x, 0 ≤ r x) (hw : ∀ x, w x ≤ C)
    (hi : Integrable r ρ) (hj : Integrable (fun x => w x*r x) ρ)
    (hpos : 0 < ∫ x, w x*r x ∂ρ) (hstart : (∫ x, r x ∂ρ) ≤ exp Δ) :
    log (∫ x, w x*r x ∂ρ) ≤ Δ + log C := by
  have h := integral_mono hj (hi.const_mul C)
    (fun x => mul_le_mul_of_nonneg_right (hw x) (hr x))
  rw [integral_const_mul] at h
  have hm := log_le_log hpos (h.trans (mul_le_mul_of_nonneg_left hstart hc.le))
  rwa [log_mul hc.ne' (exp_pos Δ).ne', log_exp, add_comm] at hm

/-- D.2(i,ii): the common reduction from a one-trial guarantee to a
    target event bound and an expected cost. The external sampler supplies
    the TV estimate and Q. First-success probabilities give the series. -/
theorem through_acceptance {μ ν target : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure target]
    {C ε N Q : ℝ} {p : Ω → ℝ} (hc : 0 < C) (he : ε ∈ Ioo (0:ℝ) 1)
    (hp : Measurable p) (hb : ∀ x, p x ∈ Icc (0:ℝ) 1)
    (ha : 1/C ≤ ∫ x, p x ∂μ)
    (htarget : ∀ A : Set Ω, MeasurableSet A →
        (∫ x in A, p x ∂μ) = (∫ x, p x ∂μ) * target.real A)
    (htrial : Rejection.TVle μ ν (min (ε/(2*C)) (1/8)))
    (hn : 0 ≤ N) (hq : N ≤ Q) :
    let b := ∫ x, p x ∂ν
    0 < b ∧ 1/b ≤ 2*C ∧
    (∀ A : Set Ω, MeasurableSet A → |(∫ x in A, p x ∂ν)/b - target.real A| ≤ ε/2) ∧
    HasSum (fun n : ℕ => (1-b)^n * N) (N/b) ∧ N/b ≤ 2*C*Q := by
  have hd : min (ε/(2*C)) (1/8) ≤ 1/(2*C) :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_right he.2.le (by positivity))
  obtain ⟨hb0,hb1,ht⟩ := Rejection.accepted hc hd htrial hp hb ha
  have hv : (∫ x, p x ∂ν) ≤ 1 := by
    simpa using integral_mono (Rejection.integrable01 (μ := ν) hp hb)
      (integrable_const (1:ℝ)) (fun x => (hb x).2)
  refine ⟨hb0,hb1,?_,Rejection.restart hb0 hv N,?_⟩
  · intro A hA
    have hh := ht A hA
    have hm := lt_of_lt_of_le (by positivity : 0 < 1/C) ha
    rw [htarget A hA, mul_div_cancel_left₀ _ hm.ne', abs_sub_comm] at hh
    apply hh.trans
    have h := mul_le_mul_of_nonneg_left (min_le_left (ε/(2*C)) (1/8)) hc.le
    exact h.trans (by field_simp; exact le_rfl)
  · rw [div_eq_mul_one_div, mul_comm N]
    exact mul_le_mul hb1 hq hn (by positivity)

end BPS.Transfer
