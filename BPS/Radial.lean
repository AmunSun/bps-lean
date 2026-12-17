module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Scalar inequalities for radial tests, bounce counts and centered weights. -/

public section

namespace BPS.Radial

theorem median_contrast (u : ℝ) :
    min (2*u) 1 - u = min u (1-u) := by
  by_cases h : 2*u ≤ 1
  · rw [min_eq_left h, min_eq_left (by linarith : u ≤ 1-u)]
    ring
  · rw [min_eq_right (by linarith : 1 ≤ 2*u), min_eq_right (by linarith : 1-u ≤ u)]

theorem layer_test (w e g : ℝ) (h : w - e ≤ g) :
    (max (w-e) 0)^2 ≤ g * max (w-e) 0 := by
  rcases le_total (w-e) 0 with h0|h0
  · rw [max_eq_right h0]
    simp
  · rw [max_eq_left h0, pow_two]
    exact mul_le_mul_of_nonneg_right h h0

theorem layer_mass (e : ℝ) :
    2*(1/2-e)^3/3 = (1-2*e)^3/12 := by ring

theorem radial_bound (M H J t m a e : ℝ)
    (hM : 0 < M) (hm : 0 < m) (ha : 0 < a) (ht : 0 ≤ t)
    (hmass : M = (1-2*e)^3/12) (hflow : M ≤ J)
    (hCS : J^2 ≤ 2*t*H) (hH : H ≤ m*a*M) :
    (1-2*e)^3 / (24*m*a) ≤ t := by
  have h₁ : M^2 ≤ J^2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left hH (show 0 ≤ 2*t by positivity)
  have h₃ : M ≤ 2*t*m*a := by
    apply le_of_mul_le_mul_right _ hM
    nlinarith
  apply (div_le_iff₀ (by positivity : 0 < 24*m*a)).mpr
  linarith

theorem small_ball_area (k : ℝ) (hk : 0 < k) :
    1/(4*k) - 2*k*(1/(4*k))^2 = 1/(8*k) := by
  field_simp
  ring

theorem bounce_count (k t n m x : ℝ) (hk : 0 < k)
    (hcomp : 2*n = m+x) (hchange : 0 ≤ x) (habs : t/(8*k) ≤ m) :
    t/(16*k) ≤ n := by
  rw [div_le_iff₀ (by positivity : 0 < 8*k)] at habs
  rw [div_le_iff₀ (by positivity : 0 < 16*k)]
  nlinarith

theorem conditional_centering (u e : ℝ) :
    u*(1-u-e)^2+(1-u)*(u+e)^2 = u*(1-u)+e^2 := by ring

theorem indicator_affine (u e i : ℝ) (hi : i^2=i) :
    (i-u-e)^2 = u*(1-u)+e^2+(1-2*u-2*e)*(i-u) := by
  nlinarith

theorem generic_centered (u e c : ℝ) (hc : 1 ≤ c) :
    c*(u*(1-u)+e^2)-e^2 ≤ c*(1/4+e^2)-e^2 := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ c) (sq_nonneg (u-1/2))]

theorem weight_bound (z b s e : ℝ) (hb : 0 < b) :
    b*(1/4-z^2+e^2)+s*(z+e)
       ≤ b*(1/4+e^2)+s^2/(4*b)+s*e := by
  field_simp
  nlinarith [sq_nonneg (2*b*z-s)]

theorem generic_improves (c e : ℝ) (hc : 1 ≤ c) (he : e^2 ≤ 1/4) :
    c*(1/4+e^2)-e^2 ≤ c^2/4 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr he),sq_nonneg (c-1)]

theorem acceptance_margin (b c e s : ℝ) (hb : 0 < b) (hc : 0 < c)
    (he : 0 ≤ e) (hs : 0 ≤ s) :
    e^2*(c*b-1) < c*(b*(1/4+e^2)+s^2/(4*b)+s*e)-e^2 := by
  have hx : 0 < c*(b/4+s^2/(4*b)+s*e) := by positivity
  linarith

theorem refresh_floor (r y D t L : ℝ) (hy : 0 < y) (ht : 0 ≤ t)
    (hzero : r*(2*D^2/y) ≤ 1) (hlog : L ≤ r*t) :
    (1+2*D^2)*L ≤ (y+r)*t := by
  rw [← mul_div_assoc, div_le_iff₀ hy] at hzero
  have hs : 0 ≤ 1+2*D^2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hlog hs, mul_le_mul_of_nonneg_right hzero ht]

theorem accepted_event (diff prob e : ℝ) (hp : 0 < prob)
    (h : diff - prob*e ≤ 0) : diff/prob ≤ e := by
  apply (div_le_iff₀ hp).mpr
  linarith

end BPS.Radial
