module

public import BPS.GateRate

/-! Proposition E.7: cost of thinning for a measurable anchor upper rate. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

variable {ν : Measure E} [IsProbabilityMeasure ν] (c : b.Initial ν γ)

/-- Expected rejected proposals, increasing truncations at the event index.
The first payment is the rejected mass of the thinned kernel. -/
noncomputable def nullMean (μ : Measure (Phase E)) (γ T : ℝ) :=
  ⨆ n, ∫⁻ z, a.charges γ (a.rejected γ) n T z ∂μ

noncomputable def trueMean (c : b.Initial ν γ) (T : ℝ) :=
  ∫⁻ t in Ioc 0 T, ENNReal.ofReal (rateAt c t)

noncomputable def allowance (ρ T : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  ENNReal.ofReal T * ENNReal.ofReal (√(2*ρ/π)*meanV E)

include c in
theorem rejected_count (hr : 0 ≤ ρ) (ht : 0 ≤ T) :
    a.nullMean (ν.prod (stdGaussian E)) γ T ≤ allowance ρ T E := by
  have hf : Measurable (budget ρ : Phase E → ℝ≥0∞) := by unfold budget; fun_prop
  apply iSup_le
  intro n
  refine (lintegral_mono (a.reward_bound γ hf
    (fun _ h x => a.first_reject c.positive.le hr h x) n ht)).trans ?_
  rw [time_average _ γ T hf]
  refine (setLIntegral_mono' measurableSet_Ioo (fun u hu =>
    average_budget c ρ hu.1.le)).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Ioo,sub_zero,mul_comm]
  rfl

theorem event_count (hr : 0 ≤ ρ) (ht : 0 ≤ T) :
    (∑' n, a.pending (ν.prod (stdGaussian E)) γ T (n+1)) ≤
      ENNReal.ofReal γ * ENNReal.ofReal T + trueMean c T + allowance ρ T E := by
  have hm : Measurable (bill b ρ γ) := by
    have := b.rate_cont
    unfold bill genuine budget
    fun_prop
  refine (a.gradient_budget _ c.positive.le ht hr).trans ?_
  rw [time_average _ γ T hm]
  refine (setLIntegral_mono' measurableSet_Ioo (fun u hu =>
    average_bill c ρ hu.1.le)).trans_eq ?_
  rw [lintegral_add_right _ measurable_const,lintegral_add_left measurable_const,
    setLIntegral_const,setLIntegral_const,Real.volume_Ioo,sub_zero,trueMean,Time.restrict,
    allowance,mul_comm (ENNReal.ofReal T)]

theorem mean_bound (T : ℝ) {K : ℝ} (hK : ∀ t, rateAt c t ≤ K) :
    trueMean c T ≤ ENNReal.ofReal K * ENNReal.ofReal T := by
  unfold trueMean
  refine (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (hK t))).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero]

theorem finite_rate (T : ℝ) : trueMean c T ≠ ∞ := by
  let K := √((∫ x, (ν.rnDeriv (Weighted.law volume b.U) x).toReal ∂ν) *
             (∫ z, b.rate z^2 ∂b.phaseLaw))
  have hk (t) : rateAt c t ≤ K := c.mean_rate t b.rate_cont.measurable (square c)
  suffices trueMean c T ≤ ENNReal.ofReal K * ENNReal.ofReal T from
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) this
  unfold trueMean
  refine (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (hk t))).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero]

/-- Proposition E.7, positive refresh. Add the initial gradient to the event count. -/
theorem propositionE7 (hr : 0 ≤ ρ) (ht : 0 ≤ T) :
    let Q := a.trial (ν.prod (stdGaussian E)) γ T
    IsProbabilityMeasure Q ∧
    Q.map Prod.fst = (tape ν (stdGaussian E) c.positive).map (c.read T) ∧
    a.nullMean (ν.prod (stdGaussian E)) γ T ≤ allowance ρ T E ∧
    (∫⁻ p, (p.2 : ℝ≥0∞) ∂Q) ≤
      ENNReal.ofReal γ * ENNReal.ofReal T + trueMean c T + allowance ρ T E := by
  have h := a.event_count c hr ht
  have hn : (∑' j, a.pending (ν.prod (stdGaussian E)) γ T (j+1)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ h
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        finite_rate c T⟩,ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have hQ := a.normalized _ c.positive.le ht hn
  exact ⟨hQ,a.same_law c ht,a.rejected_count c hr ht,
    (a.mean_events _ c.positive.le ht).trans_le h⟩

end Gate
end BPS.Blocks
