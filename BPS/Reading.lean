module

public import BPS.Core
public import BPS.Transition

/-! The centered route through Theorem 2.1. This is a reduction, not an
implementation of the PDMP. Its analytic inputs are listed below. -/

public section
open MeasureTheory ProbabilityTheory Set Real Function
open BPS.Parity BPS.Weighted
namespace BPS.Reading

variable {E H Ω S : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A x t is the original unnormalized density expanded by √η t; U is
the unnormalized proposal density, not its negative logarithm. -/
structure Geometry (m : Measure E) (A : E → ℝ → ℝ) (U : E → ℝ) (b : ℝ) : Prop where
  scale : b ∈ Icc (0:ℝ) (1/2)
  measurable : Measurable (uncurry A)
  nonneg : ∀ x t, 0 ≤ t → 0 ≤ A x t
  finite : ∀ t, 0 ≤ t → Integrable (fun x => A x t) m
  grows : ∀ x, MonotoneOn (A x) (Ici 0)
  positive : 0 < ∫ x, A x 0 ∂m
  growth : ∀ t, 0 ≤ t → (∫ x, A x t ∂m) ≤ (∫ x, A x 0 ∂m) * exp (t*b)
  proposal : Measurable U
  dominates : ∀ x, A x 0 ≤ U x
  prox : ∀ x, ∃ c : ℝ, 0 ≤ c ∧ U x ≤ exp (1/2) * (Shell.gauss c * A x c)

/-- Dimensionless time at which the algorithm tests the endpoint. -/
@[expose] noncomputable def stop (d M ε : ℝ) :=
  horizon d M (variance cap (accuracy ε)) (accuracy ε)

/-- The analytical link to the Markov process. Neither the energy inequality
nor a finite-time rate, TV guarantee, or trial count is assumed here. -/
structure Analysis (s : ℝ → Trace H) (ρ μ ν : Measure E) (d M ε : ℝ) : Prop where
  elliptic : ∀ t, 0 ≤ t → ‖(s t).w‖ ≤ (s t).z
  even : (s 0).even = 0
  odd : (s 0).odd = 0
  start : (s 0).z^2 = (∫ x, (ρ.rnDeriv μ x).toReal ∂ρ) - 1
  domain : Nonempty (Approximation H d (stop d M ε) s)
  terminal : (s (stop d M ε)).z^2 = ∫ x, Endpoint.error ν μ x ^ 2 ∂μ

structure Evolution (s : ℝ → Trace H) (ρ μ ν : Measure E) (d M ε : ℝ)
    : Prop extends Analysis s ρ μ ν d M ε where
  pair : ∃ K : Measure (E × E), K.map Prod.fst = μ ∧ K.map Prod.snd = μ ∧
    (K.withDensity (fun z => ρ.rnDeriv μ z.1)).map Prod.snd = ν

/-- No dynamical input is needed to transfer the start to the proposal. -/
theorem prepare {m : Measure E} [SFinite m] {A : E → ℝ → ℝ} {U : E → ℝ}
    {b M₀ : ℝ} {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hg : Geometry m A U b)
    (hρ : ρ ≪ law m (fun x => A x 0))
    (hi : Integrable (fun x => (ρ.rnDeriv (law m (fun x => A x 0)) x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv (law m (fun x => A x 0)) x).toReal ∂ρ) - 1 ≤ M₀)
    :
    let p := fun x => A x 0 / U x
    IsProbabilityMeasure (law m U) ∧ IsProbabilityMeasure (law m (fun x => A x 0)) ∧
    0 < (∫ x, U x ∂m) ∧ ρ ≪ law m U ∧
    Integrable (fun x => (ρ.rnDeriv (law m U) x).toReal) ρ ∧
    (∫ x, (ρ.rnDeriv (law m U) x).toReal ∂ρ) - 1 ≤ cap*(1+M₀)-1 ∧
    Measurable p ∧ (∀ x, p x ∈ Icc (0:ℝ) 1) ∧ (1/cap ≤ ∫ x, p x ∂law m U) ∧
    ∀ D : Set E, MeasurableSet D →
      (∫ x in D, p x ∂law m U) = (∫ x, p x ∂law m U)*(law m (fun x => A x 0)).real D := by
  have hf : Measurable (fun x => A x 0) :=
    hg.measurable.comp (measurable_id.prodMk measurable_const)
  have hf0 (x) := hg.nonneg x 0 le_rfl
  obtain ⟨hui,hu,hbound⟩ := Shell.of_growth hg.scale.1 hg.scale.2 hg.measurable hg.nonneg
    hg.finite hg.grows hg.positive hg.growth hg.proposal hg.dominates hg.prox
  have : IsProbabilityMeasure (law m U) :=
    probability hui (fun x => (hf0 x).trans (hg.dominates x)) hu
  have : IsProbabilityMeasure (law m (fun x => A x 0)) :=
    probability (hg.finite 0 le_rfl) hf0 hg.positive
  obtain ⟨hp,hw,ha,hid⟩ := ratio hf0 hg.dominates hf hg.proposal hg.positive hu
  have hc : 0 < cap := lt_of_lt_of_le zero_lt_one cap_bounds.1
  have hacc : 1/cap ≤ ∫ x, A x 0 / U x ∂law m U := by
    rw [ha, div_le_div_iff₀ hc hu, one_mul, mul_comm]
    exact hbound
  obtain ⟨hπ,hw'⟩ := Warm.domination hc hp hw hacc hid
  obtain ⟨hr,hr',hM⟩ := Warm.transfer hc hρ hπ hw' hi hm
  exact ⟨inferInstance,inferInstance,hu,hr,hr',hM,hp,hw,hacc,hid⟩

/-- Equation (4.3) permits the transferred bound or a smaller certified one.
In the default branch the chi-square bound is proved by prepare. -/
@[expose] def ProposalBound (m : Measure E) (U : E → ℝ) (ρ : Measure E) (M₀ M : ℝ) : Prop :=
  M = cap*(1+M₀)-1 ∨ (0 ≤ M ∧ M ≤ cap*(1+M₀)-1 ∧
    (∫ x, (ρ.rnDeriv (law m U) x).toReal ∂ρ) - 1 ≤ M)

/-- Derive the two centered test bounds for the genuine target and proposal. -/
theorem position {m : Measure E} [SFinite m] {A : E → ℝ → ℝ} {U : E → ℝ}
    {b d M₀ M ε : ℝ} {s : ℝ → Trace H}
    {ρ ν : Measure E} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hg : Geometry m A U b) (hd : 1 ≤ d) (he : 0 < ε)
    (hρ : ρ ≪ law m (fun x => A x 0))
    (hi : Integrable (fun x => (ρ.rnDeriv (law m (fun x => A x 0)) x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv (law m (fun x => A x 0)) x).toReal ∂ρ) - 1 ≤ M₀)
    (hcert : ProposalBound m U ρ M₀ M)
    (hpath : Evolution s ρ (law m U) ν d M ε) :
    let p := fun x => A x 0 / U x
    let q := ∫ x, p x ∂ν
    IsProbabilityMeasure (law m U) ∧ 0 < (∫ x, U x ∂m) ∧ ρ ≪ law m U ∧
    Integrable (fun x => (ρ.rnDeriv (law m U) x).toReal) ρ ∧
    (∫ x, (ρ.rnDeriv (law m U) x).toReal ∂ρ) ≤ cap*(1+M₀) ∧
    Measurable p ∧ (∀ x, p x ∈ Icc (0:ℝ) 1) ∧ 0 < q ∧ 1/q < 9.2 ∧
      ∀ D : Set E, MeasurableSet D →
        |(∫ x in D, p x ∂ν)/q - (law m (fun x => A x 0)).real D| ≤ accuracy ε := by
  obtain ⟨hμ,hπ,hu,hr,hr',hM,hp,hw,hacc,hid⟩ := prepare hg hρ hi hm
  have : IsProbabilityMeasure (law m U) := hμ
  have : IsProbabilityMeasure (law m (fun x => A x 0)) := hπ
  refine ⟨inferInstance,hu,hr,hr',by linarith only [hM],?_⟩
  have hsmall : (∫ x, (ρ.rnDeriv (law m U) x).toReal ∂ρ) - 1 ≤ M :=
    hcert.elim (fun h => h ▸ hM) (fun h => h.2.2)
  rw [← hpath.start] at hsmall
  have hx : 0 < accuracy ε := lt_min he (by norm_num)
  have hx' : accuracy ε ≤ 1/2 := min_le_right _ _
  have h := approximate_budget hd ((sq_nonneg _).trans hsmall) (variance_bounds hx.le hx').1 hx s
    hpath.elliptic hpath.even hpath.odd hsmall hpath.domain.some
  rw [← stop, hpath.terminal] at h
  obtain ⟨K,h₁,h₂,h₃⟩ := hpath.pair
  obtain ⟨hac,hfi,_⟩ := Moments.regular h₁ h₂ h₃ hr hr'
  exact ⟨hp,hw,Endpoint.accepted hac (Endpoint.square_integrable hac hfi) cap_bounds.1 le_rfl hx.le hx'
    h hp hw hacc hid⟩

/-- Combine a proved one-trial query bound with the terminal test. -/
theorem trials {m : Measure E} [SFinite m] {A : E → ℝ → ℝ} {U : E → ℝ}
    {b d M₀ M ε a β c : ℝ} {s : ℝ → Trace H}
    {ρ ν : Measure E} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {P : Measure Ω} {Q : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {Y : S → E} {u cost : S → ℝ}
    (hg : Geometry m A U b) (hd : 1 ≤ d) (ha : 0 < a) (hβ : a ≤ β)
    (he : 0 < ε) (he' : ε < 1) (h0 : 0 ≤ M₀)
    (hρ : ρ ≪ law m (fun x => A x 0))
    (hi : Integrable (fun x => (ρ.rnDeriv (law m (fun x => A x 0)) x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv (law m (fun x => A x 0)) x).toReal ∂ρ) - 1 ≤ M₀)
    (hcert : ProposalBound m U ρ M₀ M)
    (hpath : Evolution s ρ (law m U) ν d M ε)
    (hind : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hl : ∀ i, P.map (X i) = Q)
    (hy : Measurable Y) (hu : Measurable u)
    (hcoin : Q.map (fun z => (Y z, u z)) = ν.prod (volume.restrict (Ioc (0:ℝ) 1)))
    (hf : Measurable cost) (hfi : Integrable cost Q) (hn : ∀ z, 0 ≤ cost z)
    (hc : 0 ≤ c)
    (htrial : (∫ z, cost z ∂Q) ≤ c*(1+max (duration d a M ε)
      (√(d/a)*logFactor M₀ ε)*(11*√(β*d)))) :
    let B := Sampling.accept Y u (fun x => A x 0 / U x)
    let N := Restart.total X B (fun _ => 1)
    let queries := Restart.total X B cost
    P.real (Restart.first X B B) = 1 ∧
    (∀ D : Set E, MeasurableSet D →
      |P.real (Restart.first X B (B ∩ Y ⁻¹' D)) - (law m (fun x => A x 0)).real D| ≤ accuracy ε) ∧
    (∫ ω, N ω ∂P) < 9.2 ∧
    (∫ ω, queries ω ∂P) = (∫ z, cost z ∂Q) * (∫ ω, N ω ∂P) ∧
    (∫ ω, queries ω ∂P) ≤ 9.2*c*(1+192*11)*d*√(β/a)*logFactor M₀ ε := by
  obtain ⟨_,_,_,_,_,hp,hw,hb,hcount,herr⟩ := position hg hd he hρ hi hm hcert hpath
  obtain ⟨hterm,hN,hq,hout⟩ := Sampling.output hind hX hl hy hu hcoin hp hw hb hf hfi hn
  refine ⟨hterm, ?_, hN.trans_lt hcount, ?_, ?_⟩
  · intro D hD
    rw [hout D hD]
    exact herr D hD
  · rw [hq,hN,mul_one_div]
  · have hM : 0 ≤ M ∧ M ≤ cap*(1+M₀)-1 := by
      rcases hcert with h|h
      · rw [h]
        exact ⟨by nlinarith [cap_bounds.1], le_rfl⟩
      exact ⟨h.1,h.2.1⟩
    have hcover := covering h0 hM.1 hM.2 hd ha he he'
    have hL := log_lower h0 he he'
    have ht : 0 ≤ max (duration d a M ε) (√(d/a)*logFactor M₀ ε) :=
      (show 0 ≤ √(d/a)*logFactor M₀ ε from mul_nonneg (sqrt_nonneg _) (by linarith)).trans
        (le_max_right _ _)
    have hbl : 1/(2*4.6) ≤ ∫ x, A x 0 / U x ∂ν := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2*4.6)]
      rw [div_lt_iff₀ hb] at hcount
      linarith
    rw [hq]
    convert Cost.queries hd ha hβ hL (by norm_num : (0:ℝ) ≤ 192) (by norm_num : (0:ℝ) ≤ 11) ht
      hcover le_rfl htrial hc (by norm_num) hbl using 1
    ring

/-- Theorem 2.1, centered route, conditional on the geometry,
evolution and event-counting inputs. The output event, count and cost all refer to
the same sequence of independent records. The last accepted record is included. -/
theorem sample [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] {m : Measure E} [Measure.IsAddHaarMeasure m] [SFinite m] {A : E → ℝ → ℝ} {U : E → ℝ}
    {b d M₀ ε a β c : ℝ} {s : ℝ → Trace H}
    {ρ ν : Measure E} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {P : Measure Ω} {Q : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {Y : S → E} {u cost : S → ℝ}
    (hg : Geometry m A U b) (hd : 1 ≤ d) (ha : 0 < a) (hβ : a ≤ β)
    (he : 0 < ε) (he' : ε < 1) (h0 : 0 ≤ M₀)
    (hρ : ρ ≪ law m (fun x => A x 0))
    (hi : Integrable (fun x => (ρ.rnDeriv (law m (fun x => A x 0)) x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv (law m (fun x => A x 0)) x).toReal ∂ρ) - 1 ≤ M₀)
    (hpath : Evolution s ρ (law m U) ν d (cap*(1+M₀)-1) ε)
    (hind : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hl : ∀ i, P.map (X i) = Q)
    (hy : Measurable Y) (hu : Measurable u)
    (hcoin : Q.map (fun z => (Y z, u z)) = ν.prod (volume.restrict (Ioc (0:ℝ) 1)))
    (hf : Measurable cost) (hfi : Integrable cost Q) (hn : ∀ z, 0 ≤ cost z)
    (hc : 0 ≤ c)
    (hflight : Flight.Inputs d a β (duration d a (cap*(1+M₀)-1) ε)
      (max (duration d a (cap*(1+M₀)-1) ε) (√(d/a)*logFactor M₀ ε)) c (∫ z, cost z ∂Q))
    {σ : Measure (E × E)} [IsProbabilityMeasure σ] {V : E → ℝ} {Sₜ speed : E × E → ℝ}
    (hdim : d = (Module.finrank ℝ E : ℝ)) (hv : Measurable V) (hcv : ConvexOn ℝ univ V)
    {x₀ : E} (hv0 : V x₀ = 0) {k : ℝ} (hk : 0 < k) (huv : ∀ x, U x = k * exp (-V x))
    (hend : Moments.Cover m U V ρ σ Sₜ speed d β hflight.initial hflight.terminal) :
    let B := Sampling.accept Y u (fun x => A x 0 / U x)
    let N := Restart.total X B (fun _ => 1)
    let queries := Restart.total X B cost
    P.real (Restart.first X B B) = 1 ∧
    (∀ D : Set E, MeasurableSet D →
      |P.real (Restart.first X B (B ∩ Y ⁻¹' D)) - (law m (fun x => A x 0)).real D| ≤ ε) ∧
    (∫ ω, N ω ∂P) < 9.2 ∧
    (∫ ω, queries ω ∂P) = (∫ z, cost z ∂Q) * (∫ ω, N ω ∂P) ∧
    (∫ ω, queries ω ∂P) ≤ 9.2*c*(1+192*11)*d*√(β/a)*logFactor M₀ ε := by
  obtain ⟨hprob,hpos,hr,hri,hr2,_⟩ := position hg hd he hρ hi hm (Or.inl rfl) hpath
  have : IsProbabilityMeasure (law m U) := hprob
  obtain ⟨henergy,hslope⟩ := Moments.bounds hdim (ha.le.trans hβ) h0 hg.proposal hv hpos
    hcv hv0 hk huv hr hri hr2 hend
  have ht' : 0 ≤ duration d a (cap*(1+M₀)-1) ε :=
    div_nonneg (div_nonneg (le_max_left _ _) (parameters hd).1.le) (sqrt_nonneg _)
  have htrial := Flight.queries hd h0 he he' ha hβ hc (le_max_right _ _) ht' (le_max_left _ _)
    hflight henergy hslope
  obtain ⟨hterm,hTV,hrest⟩ :=
    trials hg hd ha hβ he he' h0 hρ hi hm (Or.inl rfl) hpath hind hX hl hy hu hcoin hf hfi hn hc htrial
  exact ⟨hterm,fun D hD => (hTV D hD).trans (min_le_left _ _),hrest⟩

end BPS.Reading
