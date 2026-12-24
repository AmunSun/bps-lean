module

public import BPS.Weighted
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Warm transfer for actual probability measures. Use
χ²(ρ‖μ) = ∫ (dρ/dμ) dρ − 1, with integrability required explicitly. -/

public section
open MeasureTheory Set
namespace BPS.Warm

variable {E : Type*} [MeasurableSpace E] {μ ν ρ : Measure E}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- The identity for all weighted events gives absolute continuity and
an almost everywhere bound on the genuine Radon–Nikodym derivative. -/
theorem domination {p : E → ℝ} {C : ℝ} (hc : 0 < C)
    (hp : Measurable p) (hw : ∀ x, p x ∈ Icc (0:ℝ) 1)
    (ha : 1/C ≤ ∫ x, p x ∂μ)
    (hid : ∀ A : Set E, MeasurableSet A →
      (∫ x in A, p x ∂μ) = (∫ x, p x ∂μ) * ν.real A) :
    ν ≪ μ ∧ ∀ᵐ x ∂μ, (ν.rnDeriv μ x).toReal ≤ C := by
  have hd (A : Set E) (hA : MeasurableSet A) : ν.real A ≤ C*μ.real A := by
    have h := integral_mono ((Rejection.integrable01 (μ := μ) hp hw).integrableOn (s := A))
      (integrable_const (1:ℝ)) (fun x => (hw x).2)
    rw [hid A hA, setIntegral_const, smul_eq_mul, mul_one] at h
    linarith only [mul_le_mul_of_nonneg_left h hc.le, mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hc).mp ha) (measureReal_nonneg (μ := ν) (s := A))]
  have hν : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have hh := hd A hA
    rw [measureReal_def, measureReal_def, h0, ENNReal.toReal_zero, mul_zero] at hh
    exact (ENNReal.toReal_eq_zero_iff (ν A)).mp (le_antisymm hh ENNReal.toReal_nonneg)
      |>.resolve_right (measure_ne_top _ _)
  have hi : Integrable (fun x => (ν.rnDeriv μ x).toReal) μ := by
    have hh := Measure.integrableOn_toReal_rnDeriv (ν := μ) (measure_ne_top ν univ)
    rwa [integrableOn_univ] at hh
  refine ⟨hν, ae_le_of_forall_setIntegral_le hi (integrable_const C) ?_⟩
  intro A hA _
  rw [Measure.setIntegral_toReal_rnDeriv hν, setIntegral_const, smul_eq_mul, mul_comm]
  exact hd A hA

/-- The two densities compose almost everywhere, including constrained targets. -/
theorem transfer {C M₀ : ℝ} (hc : 0 < C) (hρ : ρ ≪ ν) (hν : ν ≪ μ)
    (hw : ∀ᵐ x ∂μ, (ν.rnDeriv μ x).toReal ≤ C)
    (hi : Integrable (fun x => (ρ.rnDeriv ν x).toReal) ρ)
    (hm : (∫ x, (ρ.rnDeriv ν x).toReal ∂ρ) - 1 ≤ M₀) :
    ρ ≪ μ ∧ Integrable (fun x => (ρ.rnDeriv μ x).toReal) ρ ∧
    (∫ x, (ρ.rnDeriv μ x).toReal ∂ρ) - 1 ≤ C*(1+M₀)-1 := by
  have ha := hρ.trans hν
  have hle : ∀ᵐ x ∂ρ, (ρ.rnDeriv μ x).toReal ≤ C * (ρ.rnDeriv ν x).toReal := by
    filter_upwards [ha.ae_le hw, ha.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ) hρ)]
      with x hx he
    rw [← he, Pi.mul_apply, ENNReal.toReal_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx ENNReal.toReal_nonneg
  have hj : Integrable (fun x => (ρ.rnDeriv μ x).toReal) ρ :=
    (hi.const_mul C).mono' (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hle)
  have hh := integral_mono_ae hj (hi.const_mul C) hle
  rw [integral_const_mul] at hh
  refine ⟨ha,hj,?_⟩
  linarith [mul_le_mul_of_nonneg_left hm hc.le]

end BPS.Warm
