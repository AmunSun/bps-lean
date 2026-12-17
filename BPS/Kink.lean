module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! One-dimensional smoothing of an absolute-value potential and overlap estimates. -/

public section

namespace BPS.Kink

theorem inside (x l a : ℝ) (ha : 0 < a) :
    x^2/(2*a) = l*x-a*l^2/2+(a*l-x)^2/(2*a) := by
  field_simp
  ring

theorem outside (x l a : ℝ) (ha : 0 < a) :
    l*(x-a*l)+(x-(x-a*l))^2/(2*a)=l*x-a*l^2/2 := by
  field_simp
  ring

theorem gap (l a x : ℝ) (ha : 0 < a)
    (hx : 0 ≤ x) (hy : x ≤ a*l) :
    0 ≤ l*x-x^2/(2*a) ∧ l*x-x^2/(2*a) ≤ a*l^2/2 := by
  constructor
  · rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < 2*a)]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hy)]
  · rw [inside x l a ha]
    linarith [show 0 ≤ (a*l-x)^2/(2*a) by positivity]

theorem rescale (u l a : ℝ) (ha : 0 < a) :
    (a*l-a*l*u)^2/(2*a) = a*l^2*(1-u)^2/2 := by
  field_simp

theorem common_mass (w q : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) :
    w ≤ min 1 (w/q) := by
  apply le_min hw1
  rw [le_div_iff₀ hq]
  nlinarith

theorem tail_lower (p q : ℝ) (hq : 0 < q) :
    p/q-p=(p/q)*(1-q) := by
  field_simp

theorem product_step (q u : ℝ) :
    1-q*u=(1-q)+q*(1-u) := by ring

theorem split_tolerance (err bias tol : ℝ) (h : err ≤ tol-bias) :
    err+bias ≤ tol := by linarith

theorem terminal_tv (err C tol : ℝ) (hc : 0 < C)
    (h : err ≤ tol/C) : C*err ≤ tol := by
  rw [le_div_iff₀ hc] at h
  linarith

end BPS.Kink
