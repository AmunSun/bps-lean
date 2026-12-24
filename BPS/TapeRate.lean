module

public import BPS.PhaseFlow
public import BPS.Gaussian

/-! Direct change of measure in (E.28), using the stationary simulation
tape. No mixing hypothesis is needed for this bound. -/
public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS

theorem square_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x*g x ∂μ) ≤ √((∫ x, f x^2 ∂μ)*(∫ x, g x^2 ∂μ)) := by
  have h (u : Ω → ℝ) (hu : MemLp u 2 μ) :
      (∫ x, u x^2 ∂μ) = ‖hu.toLp u‖^2 := by
    rw [Flow.square]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx]
  rw [h f hf,h g hg,← mul_pow,sqrt_sq (by positivity)]
  refine le_trans ?_ (real_inner_le_norm (hf.toLp f) (hg.toLp g))
  rw [L2.inner_def]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem speed_mean :
    (∫ x, ‖x‖ ∂stdGaussian E) ≤ √(Module.finrank ℝ E : ℝ) := by
  have h : MemLp (fun x : E => ‖x‖) 2 (stdGaussian E) :=
    by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      by_cases hd : Module.finrank ℝ E = 0
      · have := Module.finrank_zero_iff.mp hd
        simp [Subsingleton.elim (α := E) _ 0]
      exact Integrable.of_integral_ne_zero ((gaussian_speed E).trans_ne (by exact_mod_cast hd))
  have hs := square_pair h (memLp_const (1:ℝ))
  simpa [gaussian_speed] using hs

namespace Blocks
open Weighted
variable {b : Blocks E D} {ρ : Measure E} [IsProbabilityMeasure ρ] {γ : ℝ}

theorem Initial.mean_rate (c : b.Initial ρ γ) (t : ℝ) {f : Phase E → ℝ}
    (hf : Measurable f) (hi : Integrable (fun z => f z^2) b.phaseLaw) :
    (∫ w, f (c.read t w) ∂tape ρ (stdGaussian E) c.positive) ≤
      √((∫ x, (ρ.rnDeriv (law volume b.U) x).toReal ∂ρ) *
        (∫ z, f z^2 ∂b.phaseLaw)) := by
  have := c.probability
  let r := fun x => (ρ.rnDeriv (law volume b.U) x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hr₂ : Integrable (fun x => r x^2) (law volume b.U) := by
    simp only [sq]
    exact (integrable_toReal_rnDeriv_mul_iff c.ac).mpr c.finite
  have hm := b.position_map.comp (b.start_map c.positive)
  have hw := c.read_map t
  have h₁ := (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr hr₂
  have h₂ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi
  have hs := square_pair (h₁.comp_measurePreserving hm) (h₂.comp_measurePreserving hw)
  have eq : (∫ w, (r ∘ (Prod.fst ∘ Prod.fst)) w ^ 2 ∂b.PacketLaw c.positive) = ∫ x, r x ∂ρ := by
    have he := integral_map (μ := b.PacketLaw c.positive) hm.measurable.aemeasurable (hr.pow_const 2).aestronglyMeasurable
    rw [hm.map_eq] at he
    refine he.symm.trans ?_
    simp only [r,sq]
    exact integral_toReal_rnDeriv_mul c.ac

  have eq' := integral_map (μ := b.PacketLaw c.positive) hw.measurable.aemeasurable (hf.pow_const 2).aestronglyMeasurable
  rw [hw.map_eq] at eq'
  rw [eq] at hs
  simp only [Function.comp_apply] at hs
  rw [← eq'] at hs
  have hmeas : Measurable (fun w : Tape E => ρ.rnDeriv (law volume b.U) w.1.1) := (Measure.measurable_rnDeriv ρ (law volume b.U)).comp hm.measurable
  have hfin := hm.quasiMeasurePreserving.ae (Measure.rnDeriv_lt_top ρ (law volume b.U))
  rw [c.change_tape,integral_withDensity_eq_integral_toReal_smul hmeas hfin]
  exact hs

end Blocks
end BPS
