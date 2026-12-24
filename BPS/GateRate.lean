module

public import BPS.GateAverage

/-! Proposition E.7 with positive refresh: integrability and both counts for the same kernel. -/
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
variable {ν : Measure E} [IsProbabilityMeasure ν] (c : b.Initial ν γ)

omit [IsProbabilityMeasure ν] in
include c in
theorem square : Integrable (fun z => b.rate z ^ 2) b.phaseLaw := by
  have := c.probability
  obtain ⟨hn,hi⟩ := b.initial_energy c.mass
  apply (Denoise.positive_square b _).1
  have hc := b.continuous_G
  refine (hi.const_mul (2*b.β)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_sq]
  have h := (b.model _).slope b.beta_pos hn x (b.G x)
  rw [real_inner_self_eq_norm_sq] at h
  change ‖b.G x‖^2 ≤ 2*b.β*b.W x
  by_cases he : b.G x = 0
  · rw [he,norm_zero,zero_pow (by decide)]
    exact mul_nonneg (by have := b.beta_pos; positivity) (hn _)
  exact le_of_mul_le_mul_left (by unfold Blocks.W; linarith only [h]) (show 0 < ‖b.G x‖^2 by positivity)

theorem integrable_rate (t : ℝ) :
    Integrable (fun w => b.rate (c.read t w)) (tape ν (stdGaussian E) c.positive) := by
  have := c.probability
  let r := fun x => (ν.rnDeriv (law volume b.U) x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hr₂ : Integrable (fun x => r x^2) (law volume b.U) := by
    simp only [sq]
    exact (integrable_toReal_rnDeriv_mul_iff c.ac).mpr c.finite
  have hm := b.position_map.comp (b.start_map c.positive)
  have h₁ := (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr hr₂
  have h₂ := (memLp_two_iff_integrable_sq b.rate_cont.measurable.aestronglyMeasurable).mpr (square c)
  have hmeas : Measurable (fun w : Tape E => ν.rnDeriv (law volume b.U) w.1.1) := (Measure.measurable_rnDeriv ν (law volume b.U)).comp hm.measurable
  have hfin := hm.quasiMeasurePreserving.ae (Measure.rnDeriv_lt_top ν (law volume b.U))
  rw [c.change_tape,integrable_withDensity_iff_integrable_smul' hmeas hfin]
  exact (h₁.comp_measurePreserving hm).integrable_mul (h₂.comp_measurePreserving (c.read_map t))

noncomputable def meanV (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ := ∫ v, ‖v‖ ∂stdGaussian E

noncomputable def rateAt (c : b.Initial ν γ) (t : ℝ) :=
  ∫ w, b.rate (c.read t w) ∂tape ν (stdGaussian E) c.positive

include c in
theorem average_budget (ρ : ℝ) (ht : 0 ≤ T) :
    (∫⁻ z, b.kernel γ (budget ρ) T z ∂ν.prod (stdGaussian E)) ≤
      ENNReal.ofReal (√(2*ρ/π)*meanV E) := by
  have := c.probability
  have hs := sqrt_nonneg (2*ρ/π)
  have hm : Integrable (fun v : E => ‖v‖) (stdGaussian E) := by
    have hi₂ : Integrable (fun v : E => ‖v‖^2) (stdGaussian E) :=
      Integrable.of_integral_ne_zero ((gaussian_speed E).trans_ne c.dimension.ne')
    exact ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hi₂).integrable (by norm_num)
  have hi : Integrable (fun z => √(2*ρ/π)*‖z.2‖) b.phaseLaw :=
    (hm.comp_snd (μ := law volume b.U)).const_mul _
  have hf : Measurable (budget ρ : Phase E → ℝ≥0∞) := by unfold budget; fun_prop
  have hj : (∫⁻ z, budget ρ z ∂b.phaseLaw) ≠ ∞ := by
    unfold budget
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
    exact ENNReal.ofReal_ne_top
  rw [transfer c ht hf hj]
  unfold budget
  rw [← ofReal_integral_eq_lintegral_ofReal ((radial c T).1.const_mul _)
    (ae_of_all _ fun _ => by positivity),integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (radial c T).2 hs)

theorem average_bill (ρ : ℝ) (ht : 0 ≤ T) :
    (∫⁻ z, b.kernel γ (bill b ρ γ) T z ∂ν.prod (stdGaussian E)) ≤
      ENNReal.ofReal γ + ENNReal.ofReal (rateAt c T) +
        ENNReal.ofReal (√(2*ρ/π)*meanV E) := by
  have := c.probability
  have hm : Measurable (budget ρ : Phase E → ℝ≥0∞) := by unfold budget; fun_prop
  have hg : Measurable (genuine b γ) := measurable_const.add b.rate_cont.measurable.ennreal_ofReal
  have hi : (∫⁻ z, budget ρ z ∂b.phaseLaw) ≠ ∞ := by
    have hi₂ : Integrable (fun v : E => ‖v‖^2) (stdGaussian E) :=
      Integrable.of_integral_ne_zero ((gaussian_speed E).trans_ne c.dimension.ne')
    have hu := ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hi₂).integrable
      (show (1:ℝ≥0∞) ≤ 2 by norm_num)
    have hv : Integrable (fun z => √(2*ρ/π)*‖z.2‖) b.phaseLaw :=
      (hu.comp_snd (μ := law volume b.U)).const_mul _
    unfold budget
    rw [← ofReal_integral_eq_lintegral_ofReal hv (ae_of_all _ fun _ => by positivity)]
    exact ENNReal.ofReal_ne_top
  have hq := (memLp_two_iff_integrable_sq
    b.rate_cont.measurable.aestronglyMeasurable).mpr (square c)
  have hn (z) : 0 ≤ b.rate z := le_max_right _ _
  have hj : (∫⁻ z, bill b ρ γ z ∂b.phaseLaw) ≠ ∞ := by
    unfold bill genuine
    rw [lintegral_add_right _ hm,lintegral_add_left measurable_const,
      ← ofReal_integral_eq_lintegral_ofReal (hq.integrable (by norm_num)) (ae_of_all _ hn)]
    simp [hi]
  have hu := average_budget c ρ ht
  rw [transfer c ht hm hi] at hu
  rw [transfer c ht (show Measurable (bill b ρ γ) from hg.add hm) hj]
  unfold bill genuine rateAt
  rw [lintegral_add_right _ (show Measurable (fun w => budget ρ (c.read T w)) from
    hm.comp (c.read_map T).measurable),lintegral_add_left measurable_const,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_rate c T) (ae_of_all _ fun _ => hn _),
    lintegral_const,measure_univ,mul_one]
  exact add_le_add le_rfl hu

end Gate
end BPS.Blocks
