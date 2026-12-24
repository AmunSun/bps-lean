module

public import BPS.Prox
public import Mathlib.Tactic.Module

/-! Geometry of sign pairing, bounce reflection and the two inscribed-ball arguments.
The statements concern points in any real inner product space, not just the drawings. -/

public section

namespace BPS.Geometry

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Theorem 5.1(b): averaging two opposite smoothness estimates kills the linear term. -/
theorem opposite (U : E → ℝ) (y g : E) (β : ℝ)
    (upper : ∀ h, U (y + h) ≤ U y + ⟪g, h⟫ + β * ‖h‖^2 / 2) (h : E) :
    U (y + h) + U (y - h) ≤ 2 * (U y + β * ‖h‖^2 / 2) := by
  have hn := upper (-h)
  rw [← sub_eq_add_neg, inner_neg_right, norm_neg] at hn
  linarith [upper h]

/-- At a critical point this is the identity, by Lean's division convention. -/
@[expose] noncomputable def reflect (g v : E) : E :=
  v - (2 * ⟪v, g⟫ / ‖g‖^2) • g

/-- §E.2: swapping the signs in the two rates is an exact identity. -/
theorem flip (g v : E) : ⟪reflect g v, g⟫ = -⟪v, g⟫ := by
  by_cases h : g = 0
  · simp [h]
  unfold reflect
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))]
  ring

theorem speed (g v : E) : ‖reflect g v‖ = ‖v‖ := by
  by_cases h : g = 0
  · simp [reflect, h]
  have hn := norm_ne_zero_iff.mpr h
  have hs : ‖reflect g v‖ ^ 2 = ‖v‖ ^ 2 := by
    unfold reflect
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    field_simp
    ring
  nlinarith [norm_nonneg (reflect g v), norm_nonneg v]

theorem involution (g v : E) : reflect g (reflect g v) = v := by
  rw [reflect, flip, mul_neg, neg_div, neg_smul, sub_neg_eq_add]
  exact sub_add_cancel _ _

/-- The supporting-plane inequality is assumed on the whole domain. -/
theorem support {C : Set E} {c z n : E} {r : ℝ} (hr : 0 ≤ r) (hn : ‖n‖ = 1)
    (ball : ∀ w : E, ‖w - c‖ ≤ r → w ∈ C)
    (plane : ∀ w ∈ C, ⟪w - z, n⟫ ≤ 0) :
    r ≤ ⟪z - c, n⟫ := by
  have h := plane (c + r • n) (ball _ (by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hn, mul_one]))
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at h
  rw [inner_sub_left]
  linarith

/-- The point on the left is independent of z. We work on the
effective domain S so that V need not take infinite values. -/
theorem pullback {S : Set E} (V : E → ℝ) (c x z : E) {r r₀ : ℝ}
    (hr : 0 < r) (h₀ : 0 < r₀) (hz : z ∈ S) (hd : ‖x - z‖ ≤ r)
    (ball : ∀ w : E, ‖w - c‖ ≤ r₀ → w ∈ S ∧ V w ≤ 1)
    (hv : ∀ u ∈ S, 0 ≤ V u)
    (hc : ∀ u ∈ S, ∀ w ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • u + b • w ∈ S ∧ V (a • u + b • w) ≤ a * V u + b * V w) :
    let y := (r₀ / (r + r₀)) • x + (r / (r + r₀)) • c
    y ∈ S ∧ V y - r / r₀ ≤ V z := by
  let w := c + (r₀ / r) • (x - z)
  have hw : ‖w - c‖ ≤ r₀ := by
    dsimp [w]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ r₀ / r)).trans_eq
      (div_mul_cancel₀ _ hr.ne')
  obtain ⟨hws, hwv⟩ := ball w hw
  have eq : (r₀ / (r + r₀)) • z + (r / (r + r₀)) • w =
      (r₀ / (r + r₀)) • x + (r / (r + r₀)) • c := by
    dsimp [w]
    rw [smul_add, smul_smul, show r / (r + r₀) * (r₀ / r) = r₀ / (r + r₀) by field_simp]
    module
  obtain ⟨hy, hyv⟩ := hc z hz w hws (r₀/(r+r₀)) (r/(r+r₀))
    (by positivity) (by positivity) (by field_simp; ring)
  rw [eq] at hy hyv
  refine ⟨hy, BPS.Reduction.r0_convex_pullback hr.le h₀ (hv _ hy) (hyv.trans ?_)⟩
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hwv)

end BPS.Geometry
