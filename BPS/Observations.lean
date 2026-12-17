module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Algebra for segment integrals, a two-coordinate rotation and ratios of means. -/

public section

namespace BPS.Observations

theorem mean_ratio (a c : ℝ) (ha : 0 < a) :
    c * (1 - 1 / a^2) / (1 + 1 / a) = c * (1 - 1 / a) := by
  have hp : 0 < 1 + 1 / a := by positivity
  apply (div_eq_iff hp.ne').mpr
  field_simp
  ring

theorem pair_norm (x y : ℝ) :
    ((x + y)^2 + (x - y)^2) / 2 = x^2 + y^2 := by ring

theorem negative_piece (u w k t : ℝ) :
    k * w * (u + t * w) = k * w * u + t * (k * w^2) := by ring

theorem positive_area (s b h : ℝ) :
    (s + b*h)^2 - s^2 = 2*b*((s + b*h/2)*h) := by ring

theorem crossing_area (s b h : ℝ) (hb : 0 < b) :
    (s + b*h)^2 / (2*b) = b/2 * (h + s/b)^2 := by
  field_simp
  ring

end BPS.Observations
