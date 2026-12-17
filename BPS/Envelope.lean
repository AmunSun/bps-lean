module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Positive-part estimates for rate envelopes, wall increments and reset costs. -/

public section

namespace BPS.Envelope

theorem delayed_upper (s z u : ℝ) (hz : 0 ≤ z) (h : u ≤ s + z) :
    max u 0 ≤ max (s + z) 0 ∧ max (s + z) 0 ≤ max s 0 + z := by
  constructor
  · exact max_le (h.trans (le_max_left _ _)) (le_max_right _ _)
  · apply max_le
    · linarith [le_max_left s (0:ℝ)]
    · exact add_nonneg (le_max_right s 0) hz

theorem residual_excess (u w e : ℝ) (hu : u ≤ w) (he : w - u ≤ e) :
    0 ≤ max w 0 - max u 0 ∧ max w 0 - max u 0 ≤ e := by
  have h0 : 0 ≤ e := by linarith
  constructor
  · exact sub_nonneg.mpr (max_le (hu.trans (le_max_left _ _)) (le_max_right _ _))
  · have hw : max w 0 ≤ max u 0 + e := by
      apply max_le
      · linarith [le_max_left u (0 : ℝ)]
      · exact add_nonneg (le_max_right _ _) h0
    linarith

theorem structured_sandwich (s u z l r b : ℝ)
    (hb : z ≤ b)
    (hu : s + z + l ≤ u) (hv : u ≤ s + z + r) :
    max u 0 ≤ max (s + z + r) 0 ∧
    max (s + z + r) 0 ≤ max (s + b + r) 0 ∧
    max (s + z + r) 0 - max u 0 ≤ r-l := by
  refine ⟨max_le (hv.trans (le_max_left _ _)) (le_max_right _ _), ?_, ?_⟩
  · apply max_le
    · exact le_trans (by linarith : s + z + r ≤ s + b + r) (le_max_left _ _)
    · exact le_max_right _ _
  · exact (residual_excess u (s + z + r) (r-l) hv (by linarith)).2

theorem wall_increment (x v t : ℝ) (ht : 0 ≤ t) :
    0 ≤ v * (min (x+t*v) 0 - min x 0) ∧
    v * (min (x+t*v) 0 - min x 0) ≤ t*v^2 := by
  by_cases hv : 0 ≤ v
  · have ha : x ≤ x+t*v := by linarith [mul_nonneg ht hv]
    have h₁ : min x 0 ≤ min (x+t*v) 0 :=
      le_min (le_trans (min_le_left _ _) ha) (min_le_right _ _)
    have h₂ : min (x+t*v) 0 - min x 0 ≤ t*v := by
      rcases le_total x 0 with h|h
      · rw [min_eq_left h]
        linarith [min_le_left (x+t*v) (0:ℝ)]
      · rw [min_eq_right h]
        linarith [min_le_right (x+t*v) (0:ℝ)]
    exact ⟨mul_nonneg hv (sub_nonneg.mpr h₁), by nlinarith [mul_le_mul_of_nonneg_left h₂ hv]⟩
  · have hn : v ≤ 0 := le_of_not_ge hv
    have ha : x+t*v ≤ x := by linarith [mul_nonpos_of_nonneg_of_nonpos ht hn]
    have h₁ : min (x+t*v) 0 ≤ min x 0 :=
      le_min (le_trans (min_le_left _ _) ha) (min_le_right _ _)
    have h₂ : t*v ≤ min (x+t*v) 0 - min x 0 := by
      rcases le_total (x+t*v) 0 with h|h
      · rw [min_eq_left h]
        linarith [min_le_left x (0:ℝ)]
      · rw [min_eq_right h]
        linarith [min_le_right x (0:ℝ)]
    exact ⟨mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr h₁),
      by nlinarith [mul_le_mul_of_nonpos_left h₂ hn]⟩

theorem reset_drift (err upper bounce refresh F Fprime c : ℝ)
    (he : err ≤ upper) (hb : 0 ≤ bounce) (hr : 0 ≤ refresh)
    (hf : 0 ≤ F) (h1 : F ≤ 1) (ode : Fprime + upper*(1-F) = c) :
    err + Fprime - (err+bounce+refresh)*F ≤ c := by
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h1),
    mul_nonneg (add_nonneg hb hr) hf]

theorem trial_cost (N prop bad realB corrections base : ℝ)
    (ha : N = 1 + base + prop) (hb : prop = bad + realB)
    (hc : bad ≤ corrections) :
    N ≤ 1 + base + realB + corrections := by linarith

theorem trace_cost (d eta outside Z C : ℝ)
    (hd : 0 ≤ d) (he : 0 < eta)
    (hs : outside * Z ≤ C * eta) :
    (2*d + d*outside/(eta*eta))*Z*eta ≤ d*(2*Z*eta+C) := by
  have haux := mul_le_mul_of_nonneg_left hs hd
  have hx : (d*outside/(eta*eta))*Z*eta*eta = d*outside*Z := by
    calc
      _ = (d*outside/(eta*eta)*(eta*eta))*Z := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos he he))]
  apply le_of_mul_le_mul_right _ he
  nlinarith

end BPS.Envelope
