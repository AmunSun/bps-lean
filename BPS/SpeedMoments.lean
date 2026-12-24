module

public import BPS.Gaussian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Exact absolute velocity moments for transport and reflection. -/

public section
open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace
namespace BPS

theorem abs_gaussian_moment {a : ℝ} {n : ℕ} (ha : 0 < a) (hn : 2*(a-1) = n) :
    (∫ x : ℝ, |x|^(n+1) ∂gaussianReal 0 1) = (√(2*π))⁻¹ * (2^a * Gamma a) := by
  let g (x : ℝ) := x^(n+1) * exp (-(1/2*x^2))
  have hg : (∫ x : ℝ, |x|^(n+1) ∂gaussianReal 0 1) =
      (√(2*π))⁻¹ * ∫ x, g |x| := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [gaussianPDFReal,smul_eq_mul,NNReal.coe_one,mul_one,sub_zero,g,sq_abs]
    rw [show -(x^2)/2 = -(1/2*x^2) by ring]
    ring
  rw [hg,integral_comp_abs]
  congr 1
  have hu := integral_rpow_mul_exp_neg_mul_Ioi ha (show (0:ℝ) < 1/2 by norm_num)
  rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two,show (1:ℝ)/(1/2) = 2 by norm_num] at hu
  rw [← hu,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [smul_eq_mul,← rpow_mul (le_of_lt hx),hn,rpow_natCast,show (2:ℝ)-1 = 1 by norm_num,
    rpow_one,rpow_two]
  unfold g
  rw [pow_succ]
  ring

theorem abs_gaussian_three :
    (∫ x : ℝ, |x|^3 ∂gaussianReal 0 1) = √(8/π) := by
  rw [abs_gaussian_moment (n := 2) (a := 2) (by norm_num) (by norm_num),
    rpow_two,show Gamma 2 = 1 by simp]
  rw [← sq_eq_sq₀ (by positivity) (sqrt_nonneg _),sq_sqrt (by positivity),mul_pow,inv_pow,
    sq_sqrt (by positivity)]
  field_simp
  ring

theorem gaussian_four :
    (∫ x : ℝ, x^4 ∂gaussianReal 0 1) = 3 := by
  have h := abs_gaussian_moment (n := 3) (a := 1/2+1+1) (by norm_num) (by norm_num)
  simp only [show (3:ℕ)+1 = 4 by rfl,Even.pow_abs (by decide : Even (4:ℕ))] at h
  rw [h,Gamma_add_one (by norm_num),Gamma_add_one (by norm_num),Gamma_one_half_eq,
    rpow_add (by norm_num : (0:ℝ) < 2),rpow_add (by norm_num : (0:ℝ) < 2),rpow_one,
    ← sqrt_eq_rpow,sqrt_mul (by norm_num)]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {u : E}

theorem unit_velocity (hu : ‖u‖ = 1) :
    MeasurePreserving (fun v => ⟪u,v⟫) (stdGaussian E) (gaussianReal 0 1) := by
  refine ⟨by fun_prop,?_⟩
  change (stdGaussian E).map (innerSL ℝ u) = _
  rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian,
    innerSL_apply_norm,hu]
  simp

theorem velocity_cubic (hu : ‖u‖ = 1) :
    (∫ v, |⟪u,v⟫|^3 ∂stdGaussian E) = √(8/π) :=
  by
    have h := unit_velocity hu
    rw [← abs_gaussian_three,← h.map_eq,integral_map h.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => |x|^3) _ from (by fun_prop : Continuous
        (fun x : ℝ => |x|^3)).aestronglyMeasurable)]

theorem velocity_fourth (hu : ‖u‖ = 1) :
    (∫ v, ⟪u,v⟫^4 ∂stdGaussian E) = 3 :=
  by
    have h := unit_velocity hu
    rw [← gaussian_four,← h.map_eq,integral_map h.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x^4) _ from (by fun_prop : Continuous
        (fun x : ℝ => x^4)).aestronglyMeasurable)]

end BPS
