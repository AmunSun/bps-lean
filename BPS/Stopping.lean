module

public import BPS.Events

/-! Termination via the finite-step estimate. On an infinite path every
uncensored step pays for another event. Fatou rules out positive mass there. -/

public section
open Real MeasureTheory Filter Set
open scoped Topology
namespace BPS.Blocks

variable {E D S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] {b : Blocks E D}
    {Q : Measure S} {ρ G : Measure E} {γ T d : ℝ} (p : b.Stages Q ρ G γ T)

@[expose] def Stages.done (i : ℕ) (s : S) :=
  (∃ j, (p.state j s).2.1 = 0) → (p.state i s).2.1 = 0

omit [BorelSpace E] in
theorem Stages.exists_done (s : S) : ∃ i, p.done i s := by
  by_cases h : ∃ j, (p.state j s).2.1 = 0
  · exact ⟨h.choose,fun _ => h.choose_spec⟩
  exact ⟨0,fun h' => (h h').elim⟩

open Classical in
@[expose] noncomputable def Stages.last (s : S) :=
  p.state (Nat.find (p.exists_done s)) s

omit [BorelSpace E] in
theorem Stages.meas_last : Measurable p.last := by
  classical
  have hm (i) : MeasurableSet {s | (p.state i s).2.1 = 0} :=
    measurableSet_eq_fun (p.meas i).snd.fst measurable_const
  have he : MeasurableSet {s | ∃ j, (p.state j s).2.1 = 0} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion hm
  apply Measurable.find p.meas (p := p.done) _ p.exists_done
  intro i
  simp only [done,imp_iff_not_or,ofPred_or]
  exact he.compl.union (hm i)

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure G]

theorem Stages.terminates (ht : 0 ≤ T) (hd : 0 < d) (hg : 0 < γ)
    (hw : ∀ x, 0 ≤ b.W x) (hi : Integrable b.W ρ)
    (hm : (∫ v, v ∂G) = 0) (hv : (∫ v, ‖v‖^2 ∂G) = d) :
    ∀ᵐ s ∂Q, ∃ i, (p.state i s).2.1 = 0 := by
  have hf := b.bank_test hd hg hw hm hv
  have hj : Integrable (fun x => b.freshBank d γ x T 0) ρ := by
    simp only [freshBank,Nat.cast_zero,mul_zero,zero_add]
    exact ((hi.const_mul γ).add (integrable_const _)).add (integrable_const _)
  have he := p.fatou ht hf (fun x v _ n hu => b.leg_step hd hg x v hu n) hj
  let L := fun i s => ENNReal.ofReal (score (b.bank d γ) (p.state i s))
  have hl := ae_lt_top (Measurable.liminf (f := L)
    (fun i => (hf.meas.comp (p.meas i)).ennreal_ofReal)) (he.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hl,ae_all_iff.mpr p.move,ae_all_iff.mpr p.rem] with s hs hmove hrem
  by_contra! h
  have hn (i : ℕ) : i ≤ (p.state i s).2.2 := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hh := hmove i
      simp only [h i,↓reduceIte] at hh
      rw [hh.resolve_left (h _)]
      exact Nat.succ_le_succ ih
  have hb := b.beta_pos
  have ha : 0 < Leg.A b.β d := by unfold Leg.A; positivity
  have htend : Tendsto (fun i => score (b.bank d γ) (p.state i s)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
    intro i
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hn i)) ha.le) ?_
    exact le_trans (le_add_of_nonneg_right (by positivity)) (b.bank_lower hd hg hw _ _ (hrem i) _)
  exact hs.ne (ENNReal.tendsto_ofReal_atTop.comp htend).liminf_eq

/-- Select the actual endpoint measurably. On the null set without a final
record, the definition returns record zero. -/
@[expose] noncomputable def Stages.complete (ht : 0 ≤ T) (hd : 0 < d) (hg : 0 < γ)
    (hw : ∀ x, 0 ≤ b.W x) (hi : Integrable b.W ρ)
    (hm : (∫ v, v ∂G) = 0) (hv : (∫ v, ‖v‖^2 ∂G) = d) : b.Run Q ρ G γ T where
  toStages := p
  Z s := (p.last s).1
  N s := (p.last s).2.2
  mz := p.meas_last.fst
  mn := p.meas_last.snd.snd
  finish := by
    classical
    filter_upwards [p.terminates ht hd hg hw hi hm hv,ae_all_iff.mpr p.move] with s h hm'
    let j := Nat.find (p.exists_done s)
    have hj : (p.state j s).2.1 = 0 := Nat.find_spec (p.exists_done s) h
    have hu : p.last s = p.state j s := rfl
    filter_upwards [eventually_ge_atTop j] with i hi'
    have hfix : p.state i s = p.state j s := by
      induction i, hi' using Nat.le_induction with
      | base => rfl
      | succ i _ ih =>
        have hh := hm' i
        simp only [show (p.state i s).2.1 = 0 by rw [ih,hj],↓reduceIte] at hh
        exact hh.trans ih
    rw [hfix,hu,← hj]

end BPS.Blocks
