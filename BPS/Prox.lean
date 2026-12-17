module

public import BPS.Reduction
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Quadratic completion, comparison on an effective domain and a Lipschitz gap bound. -/

public section

namespace BPS.Prox

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- B.1 in coordinates relative to x₀, with g finite on its effective domain. -/
theorem peel (g : E → ℝ) (x z : E) {a η : ℝ}
    (hη : 0 < η) (hc : 0 < 1 - a * η) :
    g z - a / 2 * ‖z‖^2 + ‖z - x‖^2 / (2 * η) =
    g z + ‖z - (1 - a * η)⁻¹ • x‖^2 / (2 * (η / (1 - a * η))) -
      a / 2 * ‖x‖^2 / (1 - a * η) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
  field_simp
  ring

/-- Both objectives give the same comparison on S. For a constrained minimizer, also require z ∈ S. -/
theorem prox_iff (g : E → ℝ) (S : Set E) (x z : E) {a η : ℝ}
    (hη : 0 < η) (hc : 0 < 1 - a * η) :
    IsMinOn (fun w => g w - a / 2 * ‖w‖^2 + ‖w - x‖^2 / (2 * η)) S z ↔
    IsMinOn (fun w => g w + ‖w - (1 - a * η)⁻¹ • x‖^2 /
      (2 * (η / (1 - a * η)))) S z := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, peel g x _ hη hc,
    sub_le_sub_iff_right]

omit [InnerProductSpace ℝ E] in
/-- Moreau gap from a Lipschitz bound, without assuming differentiability. -/
theorem gap {f : E → ℝ} {x z : E} {η L : ℝ} (hη : 0 < η)
    (hL : f x - f z ≤ L * ‖z - x‖)
    (hmin : IsMinOn (fun w => f w + ‖w - x‖^2 / (2*η)) Set.univ z) :
    0 ≤ f x - (f z + ‖z - x‖^2 / (2*η)) ∧
    f x - (f z + ‖z - x‖^2 / (2*η)) ≤ η*L^2/2 := by
  constructor
  · have h := hmin (Set.mem_univ x)
    simpa using sub_nonneg.mpr h
  · have h := div_nonneg (sq_nonneg (‖z - x‖ - η * L)) (show 0 ≤ 2*η by positivity)
    have hid : (‖z - x‖ - η*L)^2 / (2*η) =
        ‖z - x‖^2 / (2*η) - L*‖z - x‖ + η*L^2/2 := by field_simp; ring
    rw [hid] at h
    linarith

end BPS.Prox
