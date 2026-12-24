module

public import BPS.Branch
public import BPS.SeriesMass
public import BPS.BlockMoments

/-! The stopped tape preserves the full phase law. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open BPS.Weighted Filter

variable [IsProbabilityMeasure (law volume b.U)] {f : Phase E → ℝ≥0∞}

theorem tape_bound (hg : 0 < γ) (ht : 0 ≤ T) (hf : Measurable f)
    (hi : (∫⁻ z, f z ∂b.phaseLaw) ≠ ∞) (i n : ℕ) :
    (∫⁻ w, valueAt (b.series γ f n) (b.atStep T i w)
      ∂tape (law volume b.U) (stdGaussian E) hg) ≤ ∫⁻ z, f z ∂b.phaseLaw := by
  let ρ := law volume b.U
  let G := stdGaussian E
  induction i generalizing n with
  | zero =>
    have hm : Measurable (b.series γ f n T) :=
      (b.series_meas γ hf n).comp (measurable_const.prodMk measurable_id)
    change (∫⁻ w, b.series γ f n T w.1 ∂tape ρ G hg) ≤ _
    rw [← lintegral_map hm measurable_fst,tape,Measure.map_fst_prod,measure_univ,one_smul]
    exact (b.series_bound hg ht hf hi n).1
  | succ i ih =>
    refine le_trans ?_ (ih (n+1))
    let Y := fun w : Tape E => w.2 i
    have hy : Measurable Y := (measurable_pi_apply i).comp measurable_snd
    have hm := b.measurable_atStep T i
    have hpair := (b.fresh ρ G hg T i).map_prod_eq_prod_map_map hm.aemeasurable hy.aemeasurable
    have := draws_prob G hg
    have hu : (tape ρ G hg).map Y = draws G γ := by
      change (tape ρ G hg).map ((fun w => w i) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd,tape,Measure.map_snd_prod,
        measure_univ,one_smul,tape_law]
    rw [hu] at hpair

    let U := fun z : Record E × Draw E => valueAt (b.series γ f n) (b.stepState z.1 z.2)
    have hU : Measurable U := (b.series_meas γ hf n).comp
      (b.meas_stepState.snd.fst.prodMk b.meas_stepState.fst)
    change (∫⁻ w, U (b.atStep T i w,Y w) ∂tape ρ G hg) ≤ _
    rw [← lintegral_map hU (hm.prodMk hy),hpair,lintegral_prod _ hU.aemeasurable,
      lintegral_map hU.lintegral_prod_right' hm]
    apply lintegral_mono
    intro w
    exact b.packet_bound hg hf n _ (by cases i with
      | zero => exact ht
      | succ i => exact (b.advance _ _).1)

omit [IsProbabilityMeasure (law volume b.U)] in
theorem initial_energy (hz : 0 < ∫ x, b.U x) :
    (∀ x, 0 ≤ b.W x) ∧ Integrable b.W (law volume b.U) := by
  obtain ⟨⟨x,hx⟩,hw0,hU⟩ := b.center (Integrable.of_integral_ne_zero hz.ne')
  have hw : Continuous b.W :=
    (continuous_iff_continuousAt.mpr (fun x => (b.smooth.1 x).continuousAt)).sub continuous_const
  have hpart := (Moments.partition volume b.measurable hw.measurable hz
    (b.model _).convex hx (exp_pos _) hU).1
  have hinit : Integrable b.W (law volume b.U) := by
    apply (hpart.const_mul 2).mono' hw.aestronglyMeasurable
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hw0 y)]
    linarith only [add_one_le_exp (b.W y/2)]

  exact ⟨hw0,hinit⟩

omit [IsProbabilityMeasure (law volume b.U)] [BorelSpace E] in
theorem terminal_value (γ : ℝ) (f : Phase E → ℝ≥0∞) (z : Phase E) (n : ℕ) :
    valueAt (b.series γ f 1) (z,0,n) = f z := by
  simp [valueAt,series,res,source,free,surv,live,integrated,fly]

open scoped Topology in
omit [IsProbabilityMeasure (law volume b.U)] [BorelSpace E] in
theorem endpoint_bound {ρ G : Measure E} {Q : Measure (Tape E)} (r : b.Run Q ρ G γ T)
    {W : Reward E} (hm : Measurable (Function.uncurry W))
    (hz : ∀ z n, valueAt W (z,0,n) = f z) {C : ℝ≥0∞}
    (hb : ∀ i, (∫⁻ w, valueAt W (r.state i w) ∂Q) ≤ C) :
    (∫⁻ w, f (r.Z w) ∂Q) ≤ C := by
  let L := fun i w => valueAt W (r.state i w)
  have hl (i) : Measurable (L i) := hm.comp ((r.meas i).snd.fst.prodMk (r.meas i).fst)
  refine le_trans ?_ ((lintegral_liminf_le (μ := Q) (f := L) (u := atTop) hl).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently))
  apply lintegral_mono_ae
  filter_upwards [r.finish] with w hw
  have hu : Tendsto (fun i => L i w) atTop (𝓝 (f (r.Z w))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with i hi
    simp only [L,hi,hz]
  exact hu.liminf_eq.ge

theorem stable_bound (hg : 0 < γ) (ht : 0 ≤ T) (hf : Measurable f)
    (hi : (∫⁻ z, f z ∂b.phaseLaw) ≠ ∞) (hz : 0 < ∫ x, b.U x)
    (hd : 0 < (Module.finrank ℝ E : ℝ)) :
    (∫⁻ w, f (((b.simulate (law volume b.U) (stdGaussian E) hg ht).last w).1)
      ∂tape (law volume b.U) (stdGaussian E) hg) ≤ ∫⁻ z, f z ∂b.phaseLaw := by
  let ρ := law volume b.U
  let G := stdGaussian E
  let Q := tape ρ G hg
  let p := b.simulate ρ G hg ht
  obtain ⟨hw0,hinit⟩ := b.initial_energy hz
  let r := p.complete ht hd hg hw0 hinit integral_id_stdGaussian (gaussian_speed E)
  exact b.endpoint_bound r (b.series_meas γ hf 1) (b.terminal_value γ f) (fun i => b.tape_bound hg ht hf hi i 1)

/-- Invariance is proved for the full returned pair, at any nonnegative
horizon. The reference initial law in the deterministic readout is arbitrary. -/
theorem invariant (ρ : Measure E) [IsProbabilityMeasure ρ]
    (hg : 0 < γ) (ht : 0 ≤ T) (hz : 0 < ∫ x, b.U x)
    (hd : 0 < (Module.finrank ℝ E : ℝ)) :
    (tape (law volume b.U) (stdGaussian E) hg).map
      (fun w => ((b.simulate ρ (stdGaussian E) hg ht).last w).1) = b.phaseLaw := by
  let Q := tape (law volume b.U) (stdGaussian E) hg
  let Y := fun w => ((b.simulate ρ (stdGaussian E) hg ht).last w).1
  have hm : Measurable Y := (b.simulate ρ (stdGaussian E) hg ht).meas_last.fst
  have : IsProbabilityMeasure (Q.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  change Q.map Y = _
  apply Measure.eq_of_le_of_isProbabilityMeasure
  apply Measure.le_iff.mpr
  intro A hA
  let f := A.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hA
  have he (m : Measure (Phase E)) : (∫⁻ z, f z ∂m) = m A := by
    unfold f
    rw [lintegral_indicator_const hA,one_mul]
  rw [← he,← he,lintegral_map hf hm]
  exact b.stable_bound hg ht hf (by rw [he]; exact measure_ne_top _ _) hz hd

end BPS.Blocks
