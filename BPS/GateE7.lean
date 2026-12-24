module

public import BPS.GateZero

/-! Proposition E.7, both (E.26) and (E.27) for every nonnegative refresh rate. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

variable {ν : Measure E} [IsProbabilityMeasure ν]

theorem positive_intensity (c : b.Initial ν γ) (T : ℝ) :
    intensity b ν γ T = trueMean c T := by
  unfold intensity trueMean
  rw [Time.restrict]
  exact setLIntegral_congr_fun measurableSet_Ioo fun _ h => rate_transfer c h.1.le

theorem all_events (c : b.Initial ν 1) (hg : 0 ≤ γ) (hr : 0 ≤ ρ) (ht : 0 ≤ T) :
    let μ := ν.prod (stdGaussian E)
    IsProbabilityMeasure (a.trial μ γ T) ∧
    a.nullMean μ γ T ≤ allowance ρ T E ∧
    (∫⁻ p, (p.2 : ℝ≥0∞) ∂a.trial μ γ T) ≤
      ENNReal.ofReal γ * ENNReal.ofReal T + intensity b ν γ T + allowance ρ T E := by
  rcases hg.eq_or_lt with h|h
  · subst γ
    have hN := a.zero_events c hr ht
    have hn := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨finite_zero c T,ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) hN
    have hp := a.normalized _ le_rfl ht hn
    refine ⟨hp,a.zero_rejected c hr ht,?_⟩
    simp only [ENNReal.ofReal_zero,zero_mul,zero_add]
    exact (a.mean_events (ν.prod (stdGaussian E)) le_rfl ht).trans_le hN
  let p : b.Initial ν γ := ⟨h,c.mass,c.dimension,c.probability,c.ac,c.finite⟩
  obtain ⟨hp,_,hr',hn⟩ := a.propositionE7 p hr ht
  rw [positive_intensity p]
  exact ⟨hp,hr',hn⟩

/-- Proposition E.7. The direct kernel counts only genuine events.
The thinned simulator counts every proposal, including null events.
The gradient bound charges one additional call even if the horizon is zero. -/
theorem propositionE7_all
    (hm : 0 < ∫ x, b.U x) (hd : 0 < (Module.finrank ℝ E : ℝ))
    [IsProbabilityMeasure (Weighted.law volume b.U)]
    (hac : ν ≪ Weighted.law volume b.U)
    (hi : Integrable (fun x => (ν.rnDeriv (Weighted.law volume b.U) x).toReal) ν)
    (hg : 0 ≤ γ) (hr : 0 ≤ ρ) (ht : 0 ≤ T) :
    let μ := ν.prod (stdGaussian E)
    let Q := a.trial μ γ T
    IsProbabilityMeasure Q ∧
    Q.map Prod.fst = ((direct b).trial μ γ T).map Prod.fst ∧
    a.nullMean μ γ T ≤ allowance ρ T E ∧
    (∫⁻ p, 1 + (p.2 : ℝ≥0∞) ∂Q) ≤
      1 + ENNReal.ofReal γ * ENNReal.ofReal T + intensity b ν γ T + allowance ρ T E := by
  let c : b.Initial ν 1 := ⟨one_pos,hm,hd,inferInstance,hac,hi⟩
  obtain ⟨hp,hr',hn⟩ := a.all_events c hg hr ht
  have hD := ((direct b).all_events c hg le_rfl ht).1
  refine ⟨hp,a.equivalent _ γ ht,hr',?_⟩
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    add_assoc,add_assoc,← add_assoc (ENNReal.ofReal γ * ENNReal.ofReal T)]
  exact add_le_add le_rfl hn

end Gate
end BPS.Blocks
