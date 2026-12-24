module

public import BPS.PathCost
public import BPS.PathModel
public import BPS.Theorem21

/-! Combining structured event counts and the accepted output on a
common sequence of trials. This reduction keeps the clock and stationary
moment obligations explicit. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Denoise
open Parity Blocks Weighted GeneralRate

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D}
    {ρ : Measure E} [IsProbabilityMeasure ρ] {d ε : ℝ}

/-- Velocity symmetry and Gaussian variance give the exact second moment
of the positive part of the true signed rate. -/
theorem positive_square (b : Blocks E D) [IsProbabilityMeasure (law volume b.U)]
    (hi : Integrable (fun x => ‖b.G x‖^2) (law volume b.U)) :
    Integrable (fun z => b.rate z^2) b.phaseLaw ∧
    (∫ z, b.rate z^2 ∂b.phaseLaw) = (∫ x, ‖b.G x‖^2 ∂law volume b.U)/2 := by
  have he (x : E) : (∫ v, b.signed (x,v)^2 ∂stdGaussian E) = ‖b.G x‖^2 := by
    refine Eq.trans ?_ (velocity_square (b.G x))
    exact integral_congr_ae (ae_of_all _ fun v => congrArg (fun t : ℝ => t^2) (real_inner_comm _ _))
  have hm : Measurable b.signed := by
    have := b.continuous_G
    unfold signed; fun_prop
  have hs : Integrable (fun z => b.signed z^2) b.phaseLaw := by
    rw [phaseLaw,integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
    constructor
    · apply ae_of_all
      intro x
      by_cases h : b.G x = 0
      · simp [signed,h]
      exact Integrable.of_integral_ne_zero ((he x).trans_ne (by positivity))
    simpa only [Real.norm_eq_abs,abs_sq,he] using hi
  have hr : Integrable (fun z => b.rate z^2) b.phaseLaw := by
    apply hs.mono' (b.rate_cont.measurable.pow_const 2).aestronglyMeasurable
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs,abs_sq,Blocks.rate]
    rcases le_total (b.signed z) 0 with h|h
    · rw [max_eq_right h]; simpa using sq_nonneg (b.signed z)
    rw [max_eq_left h]
  refine ⟨hr,?_⟩
  have hflip := integral_map (μ := b.phaseLaw) b.velocity_map.measurable.aemeasurable
    (b.rate_cont.measurable.pow_const 2).aestronglyMeasurable
  rw [b.velocity_map.map_eq] at hflip
  have hsum : (∫ z, b.rate z^2 ∂b.phaseLaw) + (∫ z, b.rate (flipV z)^2 ∂b.phaseLaw) =
      ∫ x, ‖b.G x‖^2 ∂law volume b.U := by
    have hi' : Integrable (fun z => b.rate (flipV z)^2) b.phaseLaw :=
      b.velocity_map.integrable_comp_of_integrable hr
    rw [← integral_add hr hi']
    have h (z : Phase E) : b.rate z^2 + b.rate (flipV z)^2 = b.signed z^2 := by
      have hv : b.signed (flipV z) = -b.signed z := by simp [signed,flipV]
      rw [Blocks.rate,Blocks.rate,hv]
      rcases le_total (b.signed z) 0 with hu|hu
      · simp [max_eq_right hu,max_eq_left (neg_nonneg.mpr hu)]
      simp [max_eq_left hu,max_eq_right (neg_nonpos.mpr hu)]
    simp_rw [h]
    rw [integral_prod _ hs]
    simp_rw [he]
  linarith

structure Accounting (c : b.Initial ρ (Flight.refresh d 1)) (ε N : ℝ)
    {I : Type*} [MeasurableSpace I] (p : Legs I) (m : Measure I) (f : Phase E → ℝ) : Prop where
  marked : p.Marked m 4
  clock : p.count m .refresh = ENNReal.ofReal (Flight.refresh d 1) * ENNReal.ofReal (horizon5 d ε)
  speed : (∫⁻ i, ENNReal.ofReal (p.speed i * p.span i) ∂m) =
    ENNReal.ofReal (horizon5 d ε) * ENNReal.ofReal (∫ v, ‖v‖ ∂stdGaussian E)
  occupation : p.occupy m (fun i u => ENNReal.ofReal (p.actual i u)) =
    ∫⁻ t in Ioc 0 (horizon5 d ε), ENNReal.ofReal
      (∫ w, f (c.read t w) ∂tape ρ (stdGaussian E) c.positive)
  oracle : ENNReal.ofReal N ≤ 7+4*p.gradients m (horizon5 d ε)

theorem Accounting.bound {I : Type*} [MeasurableSpace I] {p : Legs I} {m : Measure I}
    {f : Phase E → ℝ} {N Q : ℝ} {c : b.Initial ρ (Flight.refresh d 1)}
    (h : Accounting c ε N p m f) (hd : 1 ≤ d) (he : 0 < ε) (he' : ε < 1)
    (hdim : d = (Module.finrank ℝ E : ℝ))
    (hw : (∫ x, (ρ.rnDeriv (law volume b.U) x).toReal ∂ρ) ≤ cap * exp 4)
    (hf : Measurable f) (hi : Integrable (fun z => f z^2) b.phaseLaw)
    (hm : (∫ z, f z^2 ∂b.phaseLaw) ≤ 113*d^2/2)
    (hq : Q ≤ 9.2*N) :
    Q ≤ 9.2*(11+3840*(7+scale))*d*√d*loss ε := by
  have hv := speed_mean (E := E)
  rw [← hdim] at hv
  refine work hd he he' rfl hv le_rfl ?_ hq
  let T := horizon5 d ε
  have ht : 0 ≤ T := (parameters5 hd he he').1
  have ha : p.occupy m (fun i u => ENNReal.ofReal (p.actual i u)) ≤
      ENNReal.ofReal T * ENNReal.ofReal (scale*d) := by
    rw [h.occupation]
    refine le_trans (lintegral_mono fun t => ENNReal.ofReal_le_ofReal
      (trace_rate c hd hw hf hi hm t)) ?_
    rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm]
  have hb := (h.marked.counts (by norm_num) h.clock h.speed).2
  have hc := h.oracle.trans (add_le_add_right (mul_le_mul_right
    (hb.trans (add_le_add_left (add_le_add_right ha _) _)) _) _)
  have hg : 0 < Flight.refresh d 1 := c.positive
  have hs : 0 ≤ scale := sqrt_nonneg _
  have hp : 0 ≤ d := by linarith
  have hv' : 0 ≤ ∫ v, ‖v‖ ∂stdGaussian E := integral_nonneg fun _ => norm_nonneg _
  change N ≤ 7+4*(1+Flight.refresh d 1*T+T*(scale*d)+T*√(2*4/π)*(∫ v, ‖v‖ ∂stdGaussian E))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_mul hs] at hc
  exact hc

/-- Mean squared gradient for the path block. The probability of each
negative coordinate is derived by the translation comparison. -/
theorem Path.fisher {ℓ : ℕ} {basis : OrthonormalBasis (Fin (ℓ+1)) ℝ E}
    {edges : OrthonormalBasis (Fin ℓ) ℝ D} (model : Path b basis edges)
    [IsProbabilityMeasure (law volume b.U)] (hz : 0 < ∫ x, b.U x) :
    Integrable (fun x => ‖b.G x‖^2) (law volume b.U) ∧
    (∫ x, ‖b.G x‖^2 ∂law volume b.U) ≤ 113*((ℓ+1:ℕ):ℝ)^2 := by
  let n := ℓ+1
  have hn16 : 16 ≤ (n:ℝ) := model.dimension
  obtain ⟨hK,hB⟩ := model.scales
  obtain ⟨hgi,hG⟩ := gradient_bound basis b.pos.le hz (orthant_local basis model.orthant model.zero hK)
  rw [hB] at hG
  refine ⟨hgi,?_⟩
  have hnp : 0 < (n:ℝ) := by linarith
  have hneg (i : Fin n) : (law volume b.U).real {x | ⟪basis i,x⟫ ≤ 0} ≤ 3/(n:ℝ) :=
    marginal hnp (basis i) (basis.orthonormal.norm_eq_one i) hz
      (compare_density basis model.orthant model.zero model.alpha hB i
        (model.signal i).1 (model.edge_slope i))
  have he₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hneg i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hnp.ne'] at he₁
  linarith only [hG,mul_le_mul_of_nonneg_left he₁ (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right hn16 hnp.le,hnp]

/-- Transfer the affine endpoint law to an arbitrary structured trial,
including a cost correlated with the endpoint. -/
theorem structured_output {S I : Type*} [MeasurableSpace S] [MeasurableSpace I]
    (Q : Measure S) [IsProbabilityMeasure Q] (Y : S → E) (cost : S → ℝ)
    (p : Legs I) (m : Measure I)
    (hg : b.MassInput) (hd : 1 ≤ d) (hpi : b.Poincare volume 1)
    (he : 0 < ε) (he' : ε < 1) (hdim : d = (Module.finrank ℝ E : ℝ))
    (hρ : ρ ≪ law volume (fun x => b.A x 0))
    (hi : Integrable (fun x => (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv (law volume (fun x => b.A x 0)) x).toReal ∂ρ) - 1 ≤ exp 4-1)
    (hY : Measurable Y) (hc : Measurable cost) (hci : Integrable cost Q) (hn : ∀ z, 0 ≤ cost z)
    (hlaw : Q.map Y = (tape ρ (stdGaussian E) (refresh_pos hd one_pos)).map
      (b.positionAt ρ hd one_pos (cap*exp 4-1) ε))
    {ℓ : ℕ} {basis : OrthonormalBasis (Fin (ℓ+1)) ℝ E}
    {edges : OrthonormalBasis (Fin ℓ) ℝ D} (model : Path b basis edges)
    (ha : ∀ c : b.Initial ρ (Flight.refresh d 1), Accounting c ε (∫ z, cost z ∂Q) p m b.rate) :
    let P := Stream.trials Q
    let X := Stream.record (S := S)
    let Z := fun z : S × ℝ => Y z.1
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
  have : IsProbabilityMeasure (Q.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have c : b.Initial ρ (Flight.refresh d 1) :=
    ⟨refresh_pos hd one_pos,hz,by linarith,hp,hr,hri⟩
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
  obtain ⟨hci',hcost⟩ := Stream.cost Q hc hci
  obtain ⟨hterm,hnum,hquery,hout⟩ := Sampling.output (Stream.independent Q)
    (fun i => measurable_pi_apply i) (Stream.law Q) (hY.comp measurable_fst)
    measurable_snd (Stream.marked Q hY) hp' hw'' hb (hc.comp measurable_fst)
    hci' (fun z => hn z.1)
  rw [funext b.accept_eq]
  simp only [Function.comp_def] at hterm hnum hquery hout
  refine ⟨hterm,fun A hA => ?_,hnum.trans_lt hN,
    (ha c).bound hd he he' hdim hw' b.rate_cont.measurable hfi (h₂.trans_le (by linarith)) ?_⟩
  · rw [hout A hA]
    exact (hTV A hA).trans (min_le_left _ _)
  rw [hquery,hcost,div_eq_inv_mul,← one_div]
  exact mul_le_mul_of_nonneg_right hN.le (integral_nonneg hn)

end BPS.Denoise
