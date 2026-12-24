module

public import BPS.GateMass
public import BPS.Structured

/-! The occupation bound for the initial law, including the Gaussian speed marginal. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

open Weighted
variable {ν : Measure E} [IsProbabilityMeasure ν] {f g : Phase E → ℝ≥0∞}

theorem time_average (μ : Measure (Phase E)) [SFinite μ] (γ T : ℝ) (hf : Measurable f) :
    (∫⁻ z, during (b.kernel γ f) T z ∂μ) =
      ∫⁻ t in Ioo 0 T, ∫⁻ z, b.kernel γ f t z ∂μ := by
  have hm : Measurable (Function.uncurry (b.kernel γ f)) :=
    Measurable.iSup fun n => b.series_meas γ hf n
  exact (lintegral_lintegral_swap hm.aemeasurable).symm

theorem transfer (c : b.Initial ν γ) (ht : 0 ≤ T)
    (hf : Measurable f) (hi : (∫⁻ z, f z ∂b.phaseLaw) ≠ ∞) :
    (∫⁻ z, b.kernel γ f T z ∂ν.prod (stdGaussian E)) =
    ∫⁻ w, f (c.read T w) ∂tape ν (stdGaussian E) c.positive := by
  have := c.probability
  have he : ν.prod (stdGaussian E) ≪ b.phaseLaw :=
    c.ac.prod Measure.AbsolutelyContinuous.rfl
  rw [tape,lintegral_prod (fun w => f (c.read T w)) (hf.comp (c.read_map T).measurable).aemeasurable]
  exact lintegral_congr_ae ((c.expect_eq ht hf hi).filter_mono he.ae_le).symm

theorem same_law (c : b.Initial ν γ) (ht : 0 ≤ T)
    [IsProbabilityMeasure (a.trial (ν.prod (stdGaussian E)) γ T)] :
    (a.trial (ν.prod (stdGaussian E)) γ T).map Prod.fst =
      (tape ν (stdGaussian E) c.positive).map (c.read T) := by
  have := c.probability
  have : IsProbabilityMeasure ((tape ν (stdGaussian E) c.positive).map (c.read T)) :=
    (Measure.isProbabilityMeasure_map_iff (c.read_map T).measurable.aemeasurable).mpr inferInstance
  apply Measure.eq_of_le_of_isProbabilityMeasure
  apply Measure.le_iff.mpr
  intro A hA
  have hf : Measurable (A.indicator (1 : Phase E → ℝ≥0∞)) := measurable_one.indicator hA
  refine (a.domination _ γ ht hA).trans_eq ?_
  have hx (m : Measure (Phase E)) : (∫⁻ z, A.indicator (1 : Phase E → ℝ≥0∞) z ∂m) = m A := by
    simp [lintegral_indicator hA]
  rw [transfer c ht hf (by rw [hx]; exact measure_ne_top _ _),
    ← lintegral_map hf (c.read_map T).measurable,hx]

theorem radial (c : b.Initial ν γ) (t : ℝ) :
    let m := tape ν (stdGaussian E) c.positive
    Integrable (fun w => ‖(c.read t w).2‖) m ∧
    (∫ w, ‖(c.read t w).2‖ ∂m) ≤ ∫ v, ‖v‖ ∂stdGaussian E := by
  have := c.probability
  obtain ⟨⟨x,hx⟩,hw0,hU⟩ := b.center (Integrable.of_integral_ne_zero c.mass.ne')
  have hw : Continuous b.W :=
    (continuous_iff_continuousAt.mpr (fun x => (b.smooth.1 x).continuousAt)).sub continuous_const
  have hpart := (Moments.partition volume b.measurable hw.measurable c.mass
    (b.model _).convex hx (exp_pos _) hU).1
  have hi := Moments.energy_integrable hw.measurable hw0 hpart c.ac c.finite
  have ht := le_max_right t 0
  let p := b.simulate ν (stdGaussian E) c.positive ht
  let r := p.complete ht c.dimension c.positive hw0 hi integral_id_stdGaussian (gaussian_speed E)
  have hm : Integrable (fun v : E => ‖v‖) (stdGaussian E) := by
    have hi₂ : Integrable (fun v : E => ‖v‖^2) (stdGaussian E) :=
      Integrable.of_integral_ne_zero ((gaussian_speed E).trans_ne c.dimension.ne')
    exact ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hi₂).integrable (by norm_num)
  have he := r.radial ht c.positive.le (g := fun x => max x 0)
    (by fun_prop) (fun _ => le_max_right _ _) (by simpa using hm)
  simp only [max_eq_left (norm_nonneg _)] at he
  exact he

end Gate
end BPS.Blocks
