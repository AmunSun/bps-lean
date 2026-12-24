module

public import BPS.Stationary
public import BPS.RealizedPairs
public import BPS.Gaussian
public import BPS.Growth
public import BPS.Gap
public import BPS.Stream
public import BPS.Cached

/-! The reading theorem with the concrete two-oracle proposal. -/

public section
open MeasureTheory ProbabilityTheory Set Real Function
open BPS.Parity BPS.Weighted
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (b : Blocks E D)

omit [CompleteSpace D] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem accept_eq (x : E) : b.accept x = b.A x 0 / b.U x := by
  rw [accept,target,U]
  split
  · rw [raw,← exp_sub,base]
    congr 1
    ring
  exact (zero_div _).symm

/-- The refresh and horizon parameters of the reading edition. -/
theorem refresh_pos {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) : 0 < Flight.refresh d a := by
  have hr := (parameters hd).1
  unfold Flight.refresh transport
  positivity

theorem duration_nonneg {d : ℝ} (hd : 1 ≤ d) (a M ε : ℝ) : 0 ≤ duration d a M ε :=
  div_nonneg (div_nonneg (le_max_left _ _) (parameters hd).1.le) (sqrt_nonneg _)

/-- Algorithm 1, with the specified initial, refresh and clock distributions. -/
@[expose] noncomputable def trialAt (ρ : Measure E) [IsProbabilityMeasure ρ]
    {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (M ε : ℝ) :=
  b.simulate ρ (stdGaussian E) (refresh_pos hd ha)
    (duration_nonneg hd a M ε)

@[expose] noncomputable def positionAt (ρ : Measure E) [IsProbabilityMeasure ρ]
    {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (M ε : ℝ) (w : Tape E) :=
  ((b.trialAt ρ hd ha M ε).last w).1.1

open Classical in
/-- Read the trace of the cached algorithm at the first frozen record.
The stopping index is shared by loggedAt_correct. -/
noncomputable def transcript (ρ : Measure E) [IsProbabilityMeasure ρ]
    {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (M ε : ℝ) (w : Tape E) :=
  let j := Nat.find ((b.trialAt ρ hd ha M ε).exists_done w)
  let z := b.loggedAt (duration d a M ε) j w
  let test := b.testLog z.1.1.1
  (z.1.1.1,test.1,z.2.2 ++ test.2)

noncomputable def callsAt (ρ : Measure E) [IsProbabilityMeasure ρ]
    {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (M ε : ℝ) (w : Tape E) : ℝ :=
  ((b.transcript ρ hd ha M ε w).2.2.length : ℝ)

theorem transcript_correct (ρ : Measure E) [IsProbabilityMeasure ρ]
    {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (M ε : ℝ) (w : Tape E) :
    let z := b.transcript ρ hd ha M ε w
    let r := (b.trialAt ρ hd ha M ε).last w
    z.1 = r.1.1 ∧ z.2.1 = b.accept r.1.1 ∧
    z.2.2.length = ((if 0 < duration d a M ε then 1 else 0) + r.2.2)*b.gradSize + b.testSize := by
  classical
  let j := Nat.find ((b.trialAt ρ hd ha M ε).exists_done w)
  obtain ⟨hr,_,hl⟩ := b.loggedAt_correct (duration_nonneg hd a M ε) w j
  dsimp only [transcript]
  rw [List.length_append,hr,hl,(b.terminal_queries _).1,(b.terminal_queries _).2]
  exact ⟨rfl,rfl,rfl⟩

theorem calls_eq (ρ : Measure E) [IsProbabilityMeasure ρ]
    {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (M ε : ℝ) (w : Tape E) :
    b.callsAt ρ hd ha M ε w =
      ((if 0 < duration d a M ε then 1 else 0) +
        (((b.trialAt ρ hd ha M ε).last w).2.2 : ℝ))*b.gradSize + b.testSize := by
  rw [callsAt,(b.transcript_correct ρ hd ha M ε w).2.2]
  by_cases ht : 0 < duration d a M ε <;> simp [ht]

/-- The one-trial bound uses neither invariance nor convergence estimates.
T₀ is a scalar comparison; the random tape is stopped at T. -/
theorem one_trial_at {d M₀ M ε a : ℝ}
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hg : b.MassInput) (hd : 1 ≤ d) (ha : 0 < a) (hpi : b.Poincare volume a)
    (he : 0 < ε) (he' : ε < 1) (h0 : 0 ≤ M₀)
    (hρ : ρ ≪ law volume (fun x => b.A x 0))
    (hi : Integrable (fun x => (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal ∂ρ) - 1 ≤ M₀)
    (hdim : d = (Module.finrank ℝ E : ℝ)) :
    let Q := tape ρ (stdGaussian E) (refresh_pos hd ha)
    let T := duration d a M ε
    let T₀ := max T (√(d/a)*logFactor M₀ ε)
    let cost := b.callsAt ρ hd ha M ε
    a ≤ b.β ∧ (∀ᵐ w ∂Q, ∃ i, (b.atStep T i w).2.1 = 0) ∧
    Measurable cost ∧ Integrable cost Q ∧ (∀ w, 0 ≤ cost w) ∧
    (∫ w, cost w ∂Q) ≤ 11*(1+T₀*(11*√(b.β*d))) := by
  let p := b.trialAt ρ hd ha M ε
  obtain ⟨t,g⟩ := b.certified hg
  obtain ⟨hp,_,hz,hr,hri,hr2,_⟩ := Reading.prepare g hρ hi hm
  have : IsProbabilityMeasure (law volume b.U) := hp
  have hi' : Integrable b.U := Integrable.of_integral_ne_zero hz.ne'
  obtain ⟨⟨x,hx⟩,hw0,hU⟩ := b.center hi'
  have hw : Continuous b.W :=
    (continuous_iff_continuousAt.mpr (fun x => (b.smooth.1 x).continuousAt)).sub continuous_const
  have hdim' : 0 < Module.finrank ℝ E := by
    have hd' : (0:ℝ) < (Module.finrank ℝ E : ℝ) := by linarith
    exact_mod_cast hd'
  have hβ := b.ordering ha hdim' hz hpi
  obtain ⟨hpart,hpart'⟩ := Moments.partition volume b.measurable hw.measurable hz
    (b.model _).convex hx (exp_pos _) hU
  rw [← hdim] at hpart'
  have hinit := Moments.energy_integrable hw.measurable hw0 hpart hr hri
  have ht := duration_nonneg hd a M ε
  have hd' := lt_of_lt_of_le zero_lt_one hd
  have hsq := (gaussian_speed E).trans hdim.symm
  have hmean : (∫ v, v ∂stdGaussian E) = 0 := integral_id_stdGaussian
  have energy := Moments.energy h0 hr hri (by linarith only [hr2]) hinit hpart hpart'
  let r := p.complete ht hd' (refresh_pos hd ha) hw0 hinit hmean hsq
  obtain ⟨hiN,heN⟩ := r.events ht hd' (refresh_pos hd ha) hw0 hinit hmean hsq
  have hn' := event_scale hd h0 he he' ha hβ (le_max_right _ _) ht (le_max_left _ _)
    energy heN
  obtain ⟨_,hfi,_,hcalls⟩ := r.charges hiN
  let f := b.callsAt ρ hd ha M ε
  have hf : Measurable f := by
    have hn : Measurable (fun w => (r.N w : ℝ)) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp r.mn
    unfold f
    rw [funext (b.calls_eq ρ hd ha M ε)]
    exact ((measurable_const.add hn).mul measurable_const).add measurable_const
  have hn (w) : 0 ≤ f w := Nat.cast_nonneg _
  have hle (w) : f w ≤ r.cost w := by
    unfold f
    rw [b.calls_eq]
    let u : ℝ := (if 0 < duration d a M ε then 1 else 0) + (r.N w : ℝ)
    change u * b.gradSize + b.testSize ≤ 7+4*u
    have hu : 0 ≤ u := by unfold u; split <;> positivity
    by_cases hL : b.L = 0 <;> simp [gradSize,testSize,hL] <;> linarith
  have hiF := hfi.mono' hf.aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn w)]
    exact hle w)
  exact ⟨hβ,p.terminates ht hd' (refresh_pos hd ha) hw0 hinit hmean hsq,hf,hiF,hn,
    (integral_mono hiF hfi hle).trans (hcalls.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hn' _) (by norm_num)))⟩

/-- Position marginal of the invariant phase law for the actual readout. -/
theorem position_invariant (ρ : Measure E) [IsProbabilityMeasure ρ]
    {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (M ε : ℝ)
    [IsProbabilityMeasure (law volume b.U)] (hz : 0 < ∫ x, b.U x)
    (hdim : d = (Module.finrank ℝ E : ℝ)) :
    (tape (law volume b.U) (stdGaussian E) (refresh_pos hd ha)).map
      (b.positionAt ρ hd ha M ε) = law volume b.U := by
  have hd' : 0 < (Module.finrank ℝ E : ℝ) := by linarith
  let Y := fun w => ((b.trialAt ρ hd ha M ε).last w).1
  have hm : Measurable Y := (b.trialAt ρ hd ha M ε).meas_last.fst
  have he := b.invariant ρ (refresh_pos hd ha)
    (duration_nonneg hd a M ε) hz hd'
  change (tape (law volume b.U) (stdGaussian E) (refresh_pos hd ha)).map (Prod.fst ∘ Y) = _
  rw [← Measure.map_map measurable_fst hm]
  change (tape (law volume b.U) (stdGaussian E) (refresh_pos hd ha)).map Y = _ at he
  rw [he,phaseLaw,Measure.map_fst_prod,measure_univ,one_smul]

theorem read_position (ρ : Measure E) [IsProbabilityMeasure ρ]
    {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (M ε : ℝ)
    (c : b.Initial ρ (Flight.refresh d a)) :
    Prod.fst ∘ c.read (duration d a M ε) = b.positionAt ρ hd ha M ε := by
  have ht := duration_nonneg hd a M ε
  have h (t : ℝ) (h' : 0 ≤ t) : c.read t =
      fun w => ((b.simulate ρ (stdGaussian E) c.positive h').last w).1 := by
    have hx : (⟨max t 0,le_max_right t 0⟩ : Set.Ici (0:ℝ)) = ⟨t,h'⟩ :=
      Subtype.ext (max_eq_left h')
    exact congrArg (fun s : Set.Ici (0:ℝ) =>
      fun w => ((b.simulate ρ (stdGaussian E) c.positive s.2).last w).1) hx
  rw [h _ ht]
  rfl

/-- Theorem 2.1 for the product-space algorithm. The phase graph,
mixing, simulation, stopping, the endpoint law and cost are derived for the
same tape. The geometric alternatives are specified by MassInput. -/
theorem sample_with_bound {d M₀ M ε a : ℝ}
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hg : b.MassInput) (hd : 1 ≤ d) (ha : 0 < a) (hpi : b.Poincare volume a)
    (he : 0 < ε) (he' : ε < 1) (h0 : 0 ≤ M₀)
    (hρ : ρ ≪ law volume (fun x => b.A x 0))
    (hi : Integrable (fun x => (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal ∂ρ) - 1 ≤ M₀)
    (hcert : Reading.ProposalBound volume b.U ρ M₀ M)
    (hdim : d = (Module.finrank ℝ E : ℝ)) :
    let Q := tape ρ (stdGaussian E) (refresh_pos hd ha)
    let P := Stream.trials Q
    let X := Stream.record (S := Tape E)
    let Y := fun z : Tape E × ℝ => b.positionAt ρ hd ha M ε z.1
    let B := Sampling.accept Y Prod.snd b.accept
    let N := Restart.total X B (fun _ => 1)
    let cost := b.callsAt ρ hd ha M ε
    let queries := Restart.total X B (fun z => cost z.1)
    (∀ᵐ w ∂Q, ∃ i, (b.atStep (duration d a M ε) i w).2.1 = 0) ∧
    P.real (Restart.first X B B) = 1 ∧
    (∀ A : Set E, MeasurableSet A →
      |P.real (Restart.first X B (B ∩ Y ⁻¹' A)) - (law volume (fun x => b.A x 0)).real A| ≤ accuracy ε) ∧
    (∫ ω, N ω ∂P) < 9.2 ∧
    (∫ ω, queries ω ∂P) = (∫ z, cost z ∂Q) * (∫ ω, N ω ∂P) ∧
    (∫ ω, queries ω ∂P) ≤ 9.2*11*(1+192*11)*d*√(b.β/a)*logFactor M₀ ε := by
  let p := b.trialAt ρ hd ha M ε
  let Q := tape ρ (stdGaussian E) (refresh_pos hd ha)
  obtain ⟨t,g⟩ := b.certified hg
  obtain ⟨hp,_,hz,hr,hri,_⟩ := Reading.prepare g hρ hi hm
  have : IsProbabilityMeasure (law volume b.U) := hp
  have hY : Measurable (b.positionAt ρ hd ha M ε) := p.meas_last.fst.fst
  have : IsProbabilityMeasure (Q.map (b.positionAt ρ hd ha M ε)) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hinv := b.position_invariant ρ hd ha M ε hz hdim
  have c : b.Initial ρ (Flight.refresh d a) :=
    ⟨refresh_pos hd ha,hz,by linarith,hp,hr,hri⟩
  have han := c.analysis (M := M) (ε := ε) ha hpi
    (c.domain_of_core ha hpi (c.core_of_pairs ha (c.realized_pairs ha hpi hd hdim)))
  rw [b.read_position ρ hd ha M ε c] at han
  have hpath : Reading.Evolution (c.trace a) ρ (law volume b.U) (Q.map (b.positionAt ρ hd ha M ε))
      d M ε := ⟨han,coupling (refresh_pos hd ha) hr hY hinv⟩
  obtain ⟨hβ,hstop,hf,hfi,hn,hcalls⟩ := b.one_trial_at (M := M) hg hd ha hpi he he' h0 hρ hi hm hdim
  have hcoin := Stream.marked Q hY
  obtain ⟨hfi',hcost⟩ := Stream.cost Q hf hfi
  have hres := Reading.trials g hd ha hβ he he' h0 hρ hi hm hcert hpath (Stream.independent Q)
    (fun i => measurable_pi_apply i) (Stream.law Q) (hY.comp measurable_fst)
    measurable_snd hcoin (hf.comp measurable_fst) hfi' (fun z => hn z.1)
    (by norm_num : (0:ℝ) ≤ 11) (hcost.le.trans hcalls)
  rw [funext b.accept_eq]
  simp only [Function.comp_def] at hres
  rw [hcost] at hres
  exact ⟨hstop,hres⟩

noncomputable abbrev trial (ρ : Measure E) [IsProbabilityMeasure ρ]
    {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (M₀ ε : ℝ) :=
  b.trialAt ρ hd ha (cap*(1+M₀)-1) ε

noncomputable abbrev position (ρ : Measure E) [IsProbabilityMeasure ρ]
    {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (M₀ ε : ℝ) :=
  b.positionAt ρ hd ha (cap*(1+M₀)-1) ε

noncomputable abbrev calls (ρ : Measure E) [IsProbabilityMeasure ρ]
    {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (M₀ ε : ℝ) :=
  b.callsAt ρ hd ha (cap*(1+M₀)-1) ε

theorem one_trial {d M₀ ε a : ℝ}
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hg : b.MassInput) (hd : 1 ≤ d) (ha : 0 < a) (hpi : b.Poincare volume a)
    (he : 0 < ε) (he' : ε < 1) (h0 : 0 ≤ M₀)
    (hρ : ρ ≪ law volume (fun x => b.A x 0))
    (hi : Integrable (fun x => (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal ∂ρ) - 1 ≤ M₀)
    (hdim : d = (Module.finrank ℝ E : ℝ)) :
    let Q := tape ρ (stdGaussian E) (refresh_pos hd ha)
    let T := duration d a (cap*(1+M₀)-1) ε
    let T₀ := max T (√(d/a)*logFactor M₀ ε)
    let cost := b.calls ρ hd ha M₀ ε
    a ≤ b.β ∧ (∀ᵐ w ∂Q, ∃ i, (b.atStep T i w).2.1 = 0) ∧
    Measurable cost ∧ Integrable cost Q ∧ (∀ w, 0 ≤ cost w) ∧
    (∫ w, cost w ∂Q) ≤ 11*(1+T₀*(11*√(b.β*d))) :=
  b.one_trial_at (M := cap*(1+M₀)-1) hg hd ha hpi he he' h0 hρ hi hm hdim

/-- Theorem 2.1 for the product-space algorithm. The phase graph,
mixing, simulation, stopping, the endpoint law and cost are derived for the
same tape. The geometric alternatives are specified by MassInput. -/
theorem sample_of_mass {d M₀ ε a : ℝ}
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hg : b.MassInput) (hd : 1 ≤ d) (ha : 0 < a) (hpi : b.Poincare volume a)
    (he : 0 < ε) (he' : ε < 1) (h0 : 0 ≤ M₀)
    (hρ : ρ ≪ law volume (fun x => b.A x 0))
    (hi : Integrable (fun x => (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal ∂ρ) - 1 ≤ M₀)
    (hdim : d = (Module.finrank ℝ E : ℝ)) :
    let Q := tape ρ (stdGaussian E) (refresh_pos hd ha)
    let P := Stream.trials Q
    let X := Stream.record (S := Tape E)
    let Y := fun z : Tape E × ℝ => b.position ρ hd ha M₀ ε z.1
    let B := Sampling.accept Y Prod.snd b.accept
    let N := Restart.total X B (fun _ => 1)
    let cost := b.calls ρ hd ha M₀ ε
    let queries := Restart.total X B (fun z => cost z.1)
    (∀ᵐ w ∂Q, ∃ i, (b.atStep (duration d a (cap*(1+M₀)-1) ε) i w).2.1 = 0) ∧
    P.real (Restart.first X B B) = 1 ∧
    (∀ A : Set E, MeasurableSet A →
      |P.real (Restart.first X B (B ∩ Y ⁻¹' A)) - (law volume (fun x => b.A x 0)).real A| ≤ ε) ∧
    (∫ ω, N ω ∂P) < 9.2 ∧
    (∫ ω, queries ω ∂P) = (∫ z, cost z ∂Q) * (∫ ω, N ω ∂P) ∧
    (∫ ω, queries ω ∂P) ≤ 9.2*11*(1+192*11)*d*√(b.β/a)*logFactor M₀ ε := by
  obtain ⟨ht,hterm,hTV,hrest⟩ :=
    b.sample_with_bound hg hd ha hpi he he' h0 hρ hi hm (Or.inl rfl) hdim
  exact ⟨ht,hterm,fun A hA => (hTV A hA).trans (min_le_left _ _),hrest⟩

/-- Theorem 2.1 with the weighted perimeter of equation (2.1).
No local volume formula, core condition or convergence estimate is an input. -/
theorem sample {d M₀ ε a : ℝ}
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hg : b.PerimeterData) (hd : 1 ≤ d) (ha : 0 < a) (hpi : b.Poincare volume a)
    (he : 0 < ε) (he' : ε < 1) (h0 : 0 ≤ M₀)
    (hρ : ρ ≪ law volume (fun x => b.A x 0))
    (hi : Integrable (fun x => (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal ∂ρ) - 1 ≤ M₀)
    (hdim : d = (Module.finrank ℝ E : ℝ)) :
    let Q := tape ρ (stdGaussian E) (refresh_pos hd ha)
    let P := Stream.trials Q
    let X := Stream.record (S := Tape E)
    let Y := fun z : Tape E × ℝ => b.position ρ hd ha M₀ ε z.1
    let B := Sampling.accept Y Prod.snd b.accept
    let N := Restart.total X B (fun _ => 1)
    let cost := b.calls ρ hd ha M₀ ε
    let queries := Restart.total X B (fun z => cost z.1)
    (∀ᵐ w ∂Q, ∃ i, (b.atStep (duration d a (cap*(1+M₀)-1) ε) i w).2.1 = 0) ∧
    P.real (Restart.first X B B) = 1 ∧
    (∀ A : Set E, MeasurableSet A →
      |P.real (Restart.first X B (B ∩ Y ⁻¹' A)) - (law volume (fun x => b.A x 0)).real A| ≤ ε) ∧
    (∫ ω, N ω ∂P) < 9.2 ∧
    (∫ ω, queries ω ∂P) = (∫ z, cost z ∂Q) * (∫ ω, N ω ∂P) ∧
    (∫ ω, queries ω ∂P) ≤ 9.2*11*(1+192*11)*d*√(b.β/a)*logFactor M₀ ε :=
  b.sample_of_mass (Or.inl hg) hd ha hpi he he' h0 hρ hi hm hdim

end BPS.Blocks
