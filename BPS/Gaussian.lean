module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

public section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace BPS

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem gaussian_speed :
    (∫ x, ‖x‖^2 ∂stdGaussian E) = (Module.finrank ℝ E : ℝ) := by
  let e := stdOrthonormalBasis ℝ E
  have he (i) : (∫ x, ‖⟪e i,x⟫‖^2 ∂stdGaussian E) = 1 := by
    have hv := variance_dual_stdGaussian (innerSL ℝ (e i))
    rw [variance_eq_integral (by fun_prop),integral_strongDual_stdGaussian,
      innerSL_apply_norm,e.orthonormal.norm_eq_one] at hv
    simpa [Real.norm_eq_abs,innerSL_apply_apply] using hv
  simp_rw [← e.sum_sq_norm_inner_right]
  rw [integral_finsetSum]
  · simp_rw [he]
    simp
  exact fun i _ => Integrable.of_integral_ne_zero ((he i).trans_ne one_ne_zero)

end BPS
