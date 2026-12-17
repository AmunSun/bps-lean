import BPS

/-!
With ideal acceptance at least 1/4 and proposal TV at most 1/100,
the reciprocal of actual acceptance is at most 8, and the error on
each accepted event is at most 1/25.
-/

open MeasureTheory Set

example {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : Ω → ℝ} (hp : Measurable p) (hb : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (ha : 1/4 ≤ ∫ x, p x ∂μ) (ht : BPS.Rejection.TVle μ ν (1/100)) :
    let b := ∫ x, p x ∂ν
    0 < b ∧ 1/b ≤ 8 ∧
    ∀ A : Set Ω, MeasurableSet A →
      |(∫ x in A, p x ∂μ)/(∫ x, p x ∂μ) - (∫ x in A, p x ∂ν)/b| ≤ 1/25 := by
  obtain ⟨hpos, htries, herr⟩ :=
    BPS.Rejection.accepted (C := 4) (by norm_num) (by norm_num) ht hp hb ha
  refine ⟨hpos, htries.trans (by norm_num), fun A hA => ?_⟩
  exact (herr A hA).trans (by norm_num)
