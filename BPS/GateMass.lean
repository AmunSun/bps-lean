module

public import BPS.GateLaw

/-! Counting all events by the survival probabilities of the event index. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

variable (μ : Measure (Phase E)) [IsProbabilityMeasure μ]

noncomputable def pending (γ T : ℝ) (n : ℕ) :=
  ∫⁻ z, a.tail γ n T z ∂μ

theorem cumulative (hg : 0 ≤ γ) (ht : 0 ≤ T) (n : ℕ) :
    (∑ i ∈ Finset.range n, a.slice μ γ T i univ) + a.pending μ γ T n = 1 := by
  rw [a.returned μ γ T MeasurableSet.univ,indicator_univ,pending]
  have hm : Measurable (a.stop γ 1 n T) :=
    (a.stop_meas γ measurable_one n).comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left hm]
  simp [a.complement hg n ht]

omit [IsProbabilityMeasure μ] in
theorem gradient_budget (hg : 0 ≤ γ) (ht : 0 ≤ T) (hr : 0 ≤ ρ) :
    (∑' j, a.pending μ γ T (j+1)) ≤
      ∫⁻ z, during (b.kernel γ (bill b ρ γ)) T z ∂μ := by
  have hm : Measurable (bill b ρ γ) := by
    have := b.rate_cont
    unfold bill genuine budget
    fun_prop
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  have ht' (i : ℕ) : Measurable (a.tail γ (i+1) T) :=
    (a.tail_meas γ (i+1)).comp (measurable_const.prodMk measurable_id)
  unfold pending
  rw [← lintegral_finsetSum _ (fun i _ => ht' i)]
  apply lintegral_mono
  intro z
  have hh := a.reward_bound γ hm (a.first_cost hg hr) n ht z
  rw [a.partial_events] at hh
  simpa only [Finset.sum_apply] using hh

omit [IsProbabilityMeasure μ] in
theorem trial_map (γ T : ℝ) {A : Set (Phase E)} (hA : MeasurableSet A) :
    (a.trial μ γ T).map Prod.fst A = ∑' i, a.slice μ γ T i A := by
  rw [Measure.map_apply measurable_fst hA,trial,Measure.sum_apply _ (measurable_fst hA)]
  apply tsum_congr
  intro i
  rw [Measure.map_apply (show Measurable (fun z : Phase E => (z,i)) by fun_prop) (measurable_fst hA)]
  rfl

omit [IsProbabilityMeasure μ] in
theorem domination (γ : ℝ) (ht : 0 ≤ T) {A : Set (Phase E)} (hA : MeasurableSet A) :
    (a.trial μ γ T).map Prod.fst A ≤
    ∫⁻ z, b.kernel γ (A.indicator 1) T z ∂μ := by
  rw [a.trial_map μ γ T hA,ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  rw [a.returned μ γ T hA n]
  apply lintegral_mono
  intro z
  exact (a.stop_le_series γ (measurable_one.indicator hA) n ht z).trans
    (le_iSup (fun k => b.series γ (A.indicator 1) k T z) n)

theorem normalized (hg : 0 ≤ γ) (ht : 0 ≤ T)
    (h : (∑' i, a.pending μ γ T (i+1)) ≠ ∞) :
    IsProbabilityMeasure (a.trial μ γ T) := by
  constructor
  have hmap := a.trial_map μ γ T MeasurableSet.univ
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hmap
  rw [hmap]
  have hl := (ENNReal.tendsto_nat_tsum (fun i => a.slice μ γ T i univ)).comp
    (Filter.tendsto_add_atTop_nat 1)
  have hs := hl.add (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h)
  rw [add_zero] at hs
  exact tendsto_nhds_unique hs (tendsto_const_nhds.congr (fun n =>
    (a.cumulative μ hg ht (n+1)).symm))

omit [IsProbabilityMeasure μ] in
theorem before (γ T : ℝ) (n : ℕ) :
    a.trial μ γ T {p | p.2 < n} = ∑ i ∈ Finset.range n, a.slice μ γ T i univ := by
  have hm : MeasurableSet {p : Phase E × ℕ | p.2 < n} :=
    measurable_snd (measurableSet_lt measurable_id measurable_const)
  rw [trial,Measure.sum_apply _ hm,tsum_eq_sum (s := Finset.range n)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Measure.map_apply (show Measurable (fun z : Phase E => (z,i)) by fun_prop) hm]
    simp [Set.preimage,Finset.mem_range.mp hi]
  intro i hi
  rw [Measure.map_apply (show Measurable (fun z : Phase E => (z,i)) by fun_prop) hm]
  simp [Set.preimage,mt Finset.mem_range.mpr hi]

theorem mean_events (hg : 0 ≤ γ) (ht : 0 ≤ T)
    [IsProbabilityMeasure (a.trial μ γ T)] :
    (∫⁻ p, (p.2 : ℝ≥0∞) ∂a.trial μ γ T) = ∑' i, a.pending μ γ T (i+1) := by
  let S := fun i : ℕ => {p : Phase E × ℕ | p.2 < i+1}
  have hm (i) : MeasurableSet (S i) :=
    measurable_snd (measurableSet_lt measurable_id measurable_const)
  let f := fun i => (S i)ᶜ.indicator (1 : Phase E × ℕ → ℝ≥0∞)
  have he (p : Phase E × ℕ) : (p.2 : ℝ≥0∞) = ∑' i, f i p := by
    rw [tsum_eq_sum (s := Finset.range p.2)]
    · have h (i : ℕ) (hi : i ∈ Finset.range p.2) : f i p = 1 := by
        exact indicator_of_mem (show p ∈ (S i)ᶜ from Nat.not_lt.mpr (Finset.mem_range.mp hi)) _
      rw [Finset.sum_congr rfl h]
      simp
    intro i hi
    exact indicator_of_notMem (notMem_compl_iff.mpr (show p ∈ S i from
      Nat.lt_succ_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi)))) _
  simp_rw [he]
  rw [lintegral_tsum (f := f) (fun i => (measurable_one.indicator (hm i).compl).aemeasurable)]
  apply tsum_congr
  intro i
  unfold f
  rw [lintegral_indicator (hm i).compl]
  simp only [Pi.one_apply,setLIntegral_const,one_mul]
  apply (ENNReal.add_right_inj (measure_ne_top (a.trial μ γ T) (S i))).mp
  rw [measure_add_measure_compl (hm i),measure_univ]
  unfold S
  rw [a.before,a.cumulative μ hg ht]

end Gate
end BPS.Blocks
