module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-! Completing squares in the dissipation form and optimizing rate parameters. -/

public section

namespace BPS.Rates

theorem odd_square (r t y w : ℝ) (hy : t < y) :
    r*w+(t*(y-r)-w)^2/(4*(y-t)) =
    r*(t-r)*y+(w-t*(y-r)+2*r*(y-t))^2/(4*(y-t)) := by
  have hp : 0 < y-t := by linarith
  field_simp
  ring

theorem best_weight (r t y w : ℝ) (hy : t < y) :
    r*(t-r)*y ≤ r*w+(t*(y-r)-w)^2/(4*(y-t)) := by
  rw [odd_square r t y w hy]
  have hp : 0 < y-t := by linarith
  exact le_add_of_nonneg_right (by positivity)

theorem best_cross (t r : ℝ) (hr : 0 < r) (ht : r < t) :
    4*(t-r)/t^2 ≤ 1/r := by
  have hp : 0 < t := by linarith
  field_simp
  nlinarith [sq_nonneg (t-2*r)]

theorem rate_necessary (t r y m b : ℝ) (hr : 0 < r) (ht : r < t)
    (hy : 0 < y) (hm : 0 < m)
    (h : 4*(t-r)/t^2 * (1-r*y) ≥ m + b^2/y) :
    m+2*b ≤ 1/r := by
  have hpos : 0 < m+b^2/y := by positivity
  have ht' : 0 < t := by linarith
  have hn : 0 ≤ 1-r*y := by
    by_contra! hneg
    have h0 : 0 < t-r := by linarith
    have hh : 0 < 4*(t-r)/t^2 := by positivity
    linarith [mul_neg_of_pos_of_neg hh hneg]
  have hcross := mul_le_mul_of_nonneg_right (best_cross t r hr ht) hn
  have hsq : 2*b ≤ y+b^2/y := by
    field_simp
    nlinarith [sq_nonneg (y-b)]
  have hx : 1/r*(1-r*y) = 1/r-y := by field_simp
  linarith

theorem attained (r m b : ℝ) (hr : 0 < r) (_hb : 0 < b)
    (h : m+2*b = 1/r) :
    4*(2*r-r)/(2*r)^2 * (1-r*b) = m+b^2/b := by
  have hm : m = 1/r-2*b := by linarith
  rw [hm]
  field_simp
  ring

theorem optimal_energy (r y : ℝ) :
    2*r*(y-r)-2*r*(y-2*r) = 2*r^2 := by ring

theorem dissipation (P X Y Z W A K r y : ℝ)
    (hr : 0 < r) (hy : 2*r < y) (hW : W^2 ≤ P^2)
    (h : r*(K^2 + y + A^2/y) ≤ 1) :
    0 ≤ r*P^2-2*r^3*W^2+y*X^2+(y-2*r)*Y^2+Z^2
        -2*r*P*(A*X+K*Z)-2*r*(y-2*r)*W*Y := by
  have h1 : 0 < y := by linarith
  have ha := div_nonneg (sq_nonneg (y*X-r*P*A)) (le_of_lt h1)
  have hb := mul_nonneg (show 0 ≤ y-2*r by linarith) (sq_nonneg (Y-r*W))
  have hc := sq_nonneg (Z-r*P*K)
  have hd := mul_le_mul_of_nonneg_left hW (show 0 ≤ r^2*y by positivity)
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ r*P^2 by positivity)
  have ha' : 0 ≤ y*X^2-2*r*P*A*X+r^2*P^2*A^2/y := by
    apply le_trans ha
    field_simp
    exact le_of_eq (by ring)
  simp only [div_eq_mul_inv] at ha' he
  linarith only [ha',hb,hc,hd,he]

theorem marginal (P X Y W r H : ℝ) (hw : W^2 ≤ P^2)
    (h : P^2+X^2+Y^2-4*r*W*Y+2*r^2*W^2 ≤ 2*H) :
    (1-2*r^2)*P^2 ≤ 2*H := by
  nlinarith [sq_nonneg (Y-2*r*W), sq_nonneg X,
    mul_le_mul_of_nonneg_left hw (sq_nonneg r)]

theorem leading_cost (u v F m D : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hf : 0 < F) (hm : 0 < m)
    (h : 2*u^3+(F+m)*u^2 = 2*F*D^2) :
    (F+u)*(m+u+2*D^2/u) ≤ (F+v)*(m+v+2*D^2/v) := by
  have aux : (F+v)*(m+v+2*D^2/v) - (F+u)*(m+u+2*D^2/u)
      = (v-u)^2*(v+2*u+F+m)/v := by
    field_simp
    linear_combination (v-u)*h
  apply sub_nonneg.mp
  rw [aux]
  positivity

theorem curvature_lower (y b w m q : ℝ) (hy : 0 < y) (hq : q^2 = 2) :
    (2*q+m)*b*w ≤ y*w^2+m*b*w+2*b^2/y := by
  field_simp
  nlinarith [sq_nonneg (y*w-q*b), congrArg (fun a => a*b^2) hq]

theorem curvature_identity (y d z t : ℝ)
    (h : t*y^2 = 2*t*d^2+2*d) :
    t*(y^2*(1-z^2)+2*(1+d*z)^2) =
    t*(y^2*(1-t^2)+2*(1+d*t)^2)-2*d*(z-t)^2 := by
  linear_combination (t^2-z^2)*h

theorem curvature_peak (y d z t : ℝ) (hd : 0 < d) (ht : 0 < t)
    (h : t*y^2 = 2*t*d^2+2*d) :
    y^2*(1-z^2)+2*(1+d*z)^2 ≤ y^2*(1-t^2)+2*(1+d*t)^2 := by
  apply le_of_mul_le_mul_left _ ht
  rw [curvature_identity y d z t h]
  exact sub_le_self _ (by positivity)

theorem curvature_scale (y d t : ℝ) (ht : 0 < t) (hu : t < 1)
    (hc : t+d*(2*t^2-1)=0) (hy : y^2*(1-t^2)=2*(1+d*t)^2) :
    t*y^2 = 2*t*d^2+2*d := by
  have hx : 0 < 1-t^2 := by nlinarith
  apply mul_right_cancel₀ hx.ne'
  linear_combination t*hy + 2*(1+d*t)*hc

end BPS.Rates
