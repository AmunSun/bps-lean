module

public import BPS.CrossTrial
public import BPS.UnitGap
public import BPS.PathWarm

/-! Corollary 5.2, with the actual crossing clock. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Denoise
open Blocks Weighted Parity
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D}
    {ρ : Measure E} [IsProbabilityMeasure ρ] {d ε : ℝ}
    {ℓ : ℕ} {basis : OrthonormalBasis (Fin (ℓ+1)) ℝ E}
    {edges : OrthonormalBasis (Fin ℓ) ℝ D}

theorem Path.output (model : Path b basis edges)
    (hg : b.MassInput) (hd : 1 ≤ d) (hpi : b.Poincare volume 1)
    (he : 0 < ε) (he' : ε < 1) (hdim : d = (Module.finrank ℝ E : ℝ))
    (hρ : ρ ≪ law volume (fun x => b.A x 0))
    (hi : Integrable (fun x => (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal ∂ρ) - 1 ≤ exp 4-1)
    :
    let Q := model.draw ρ d ε
    let Y := fun z : Phase E × ℕ => z.1.1
    let cost := calls b (horizon5 d ε)
    ∃ _ : IsProbabilityMeasure Q,
    let P := Stream.trials Q
    let X := Stream.record (S := Phase E × ℕ)
    let Z := fun z : (Phase E × ℕ) × ℝ => Y z.1
    let B := Sampling.accept Z Prod.snd b.accept
    let N := Restart.total X B (fun _ => 1)
    let queries := Restart.total X B (fun z => cost z.1)
    P.real (Restart.first X B B) = 1 ∧
    (∀ A : Set E, MeasurableSet A →
      |P.real (Restart.first X B (B ∩ Z ⁻¹' A)) - (law volume (fun x => b.A x 0)).real A| ≤ ε) ∧
    (∫ ω, N ω ∂P) < 9.2 ∧
    (∫ ω, queries ω ∂P) ≤ 9.2*(11+3840*(7+scale))*d*√d*loss ε := by
  let M := cap*exp 4-1
  obtain ⟨_,g⟩ := b.certified hg
  obtain ⟨hp,_,hz,hr,hri,hw,_⟩ := Reading.prepare g hρ hi hm
  have : IsProbabilityMeasure (law volume b.U) := hp
  obtain ⟨hgi,hgg⟩ := model.fisher hz
  have hd' : d = ((ℓ+1:ℕ):ℝ) := by
    rw [hdim,Module.finrank_eq_card_basis basis.toBasis,Fintype.card_fin]
  rw [← hd'] at hgg
  obtain ⟨hfi,h₂⟩ := positive_square b hgi
  let T := horizon5 d ε
  let γ := Flight.refresh d 1
  let Q := model.draw ρ d ε
  let Y := fun z : Phase E × ℕ => z.1.1
  have hY : Measurable Y := measurable_fst.fst
  have c : b.Initial ρ (Flight.refresh d 1) :=
    ⟨refresh_pos hd one_pos,hz,by linarith,hp,hr,hri⟩
  have ht : 0 ≤ T := (parameters5 hd he he').1
  obtain ⟨hQ,hl,_,hcount⟩ := model.gate.propositionE7 c (by norm_num) ht
  have : IsProbabilityMeasure Q := hQ
  have hlaw : Q.map Y = (tape ρ (stdGaussian E) (refresh_pos hd one_pos)).map
      (b.positionAt ρ hd one_pos M ε) := by
    change Q.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst]
    change Q.map Prod.fst = _ at hl
    rw [hl,Measure.map_map measurable_fst (c.read_map _).measurable]
    rw [← b.read_position ρ hd one_pos M ε c]
    rfl
  have : IsProbabilityMeasure (Q.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have han := c.analysis (M := M) (ε := ε) one_pos hpi
    (c.domain_of_core one_pos hpi (c.core_of_pairs one_pos (c.realized_pairs one_pos hpi hd hdim)))
  rw [b.read_position ρ hd one_pos M ε c] at han
  have hpath : Reading.Evolution (c.trace 1) ρ (law volume b.U) (Q.map Y) d M ε := by
    rw [hlaw]
    exact ⟨han,coupling (refresh_pos hd one_pos) hr
      (b.trialAt ρ hd one_pos M ε).meas_last.fst.fst (b.position_invariant ρ hd one_pos M ε hz hdim)⟩
  obtain ⟨_,_,_,_,hw',hp',hw'',hb,hN,hTV⟩ := Reading.position g hd he hρ hi hm
    (Or.inl (show M = cap*(1+(exp 4-1))-1 by rw [add_sub_cancel])) hpath
  rw [add_sub_cancel] at hw'
  have hv : Gate.meanV E ≤ √d := by
    rw [hdim]
    exact speed_mean
  have hmean := Gate.mean_bound c T (fun t => trace_rate c hd hw' b.rate_cont.measurable hfi
    (h₂.trans_le (by linarith)) t)
  have hg' : 0 < γ := c.positive
  have hs : 0 ≤ scale := sqrt_nonneg _
  have hv0 : 0 ≤ Gate.meanV E := integral_nonneg fun _ => norm_nonneg _
  have hd0 : 0 ≤ d := by linarith
  let A := γ*T + T*(scale*d) + T*√(2*4/π)*Gate.meanV E
  have hA : 0 ≤ A := by unfold A; positivity
  have hq : (∫⁻ z, (z.2:ℝ≥0∞) ∂Q) ≤ ENNReal.ofReal A := by
    refine hcount.trans ((add_le_add (add_le_add le_rfl hmean) le_rfl).trans_eq ?_)
    unfold Gate.allowance A
    rw [mul_comm (ENNReal.ofReal (scale*d)),← ENNReal.ofReal_mul hg'.le,
      ← ENNReal.ofReal_mul ht,← ENNReal.ofReal_mul ht,← ENNReal.ofReal_add (by positivity)
      (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),mul_assoc T]
  obtain ⟨hc,hci,hn,hN'⟩ := calls_bound (T := T) b Q hA hq
  rw [show 1+A = 1+γ*T+T*(scale*d)+T*√(2*4/π)*Gate.meanV E by unfold A; ring] at hN'
  obtain ⟨hci',hcost⟩ := Stream.cost Q hc hci
  obtain ⟨hterm,hnum,hquery,hout⟩ := Sampling.output (Stream.independent Q)
    (fun i => measurable_pi_apply i) (Stream.law Q) (hY.comp measurable_fst)
    measurable_snd (Stream.marked Q hY) hp' hw'' hb (hc.comp measurable_fst)
    hci' (fun z => hn z.1)
  rw [funext b.accept_eq]
  simp only [Function.comp_def] at hterm hnum hquery hout
  refine ⟨hQ,hterm,fun A hA => ?_,hnum.trans_lt hN,
    work hd he he' rfl hv le_rfl hN' ?_⟩
  · rw [hout A hA]
    exact (hTV A hA).trans (min_le_left _ _)
  rw [hquery,hcost,div_eq_inv_mul,← one_div]
  exact mul_le_mul_of_nonneg_right hN.le (integral_nonneg hn)

/-- Corollary 5.2 (nonnegative path denoising). The only model input
is the block specification for (5.3). The law of the initial position
is the orthant restriction of the unit-covariance Gaussian centered at b.o.
No gap, initial χ² estimate, mass bound or simulator identity is assumed. -/
theorem Path.corollary52 (model : Path b basis edges) (he : 0 < ε) (he' : ε < 1) :
    let d := ((ℓ+1 : ℕ) : ℝ)
    let ρ := law volume (tilt b 0)
    let Q := model.draw ρ d ε
    let Y := fun z : Phase E × ℕ => z.1.1
    let cost := calls b (horizon5 d ε)
    ∃ _ : IsProbabilityMeasure Q,
    let P := Stream.trials Q
    let X := Stream.record (S := Phase E × ℕ)
    let Z := fun z : (Phase E × ℕ) × ℝ => Y z.1
    let B := Sampling.accept Z Prod.snd b.accept
    let N := Restart.total X B (fun _ => 1)
    let queries := Restart.total X B (fun z => cost z.1)
    P.real (Restart.first X B B) = 1 ∧
    (∀ A : Set E, MeasurableSet A →
      |P.real (Restart.first X B (B ∩ Z ⁻¹' A)) - (law volume (fun x => b.A x 0)).real A| ≤ ε) ∧
    (∫ ω, N ω ∂P) < 9.2 ∧
    (∫ ω, queries ω ∂P) ≤ 9.2*(11+3840*(7+scale))*d*√d*loss ε := by
  have hd : 1 ≤ ((ℓ+1:ℕ):ℝ) := by linarith [model.dimension]
  have hdim : ((ℓ+1:ℕ):ℝ) = (Module.finrank ℝ E : ℝ) := by
    rw [Module.finrank_eq_card_basis basis.toBasis,Fintype.card_fin]
  obtain ⟨hp,hρ,hi,hm⟩ := model.warm
  obtain ⟨_,g⟩ := b.certified model.mass
  have hz := (Reading.prepare g hρ hi hm).2.2.1
  exact model.output model.mass hd (b.unit_gap model.alpha hz) he he' hdim hρ hi hm

end BPS.Denoise
