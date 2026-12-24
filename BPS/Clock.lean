module

public import BPS.Envelope
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp

/-! Inverting the integrated affine rate and comparing two stages of thinning. -/

public section

namespace BPS.Clock
open Real

@[expose] noncomputable def time (s b E : ℝ) :=
  if 0 ≤ s then 2*E/(s+√(s^2+2*b*E)) else -s/b+√(2*E/b)

/-- Algorithm 1: inversion for the nonzero-speed case. The zero-speed clock never rings. -/
theorem inverse {s b E : ℝ} (hb : 0 < b) (he : 0 < E) :
    0 < time s b E ∧
    ((max (s+b*time s b E) 0)^2 - (max s 0)^2)/(2*b) = E := by
  unfold time
  split
  next hs =>
    have hd : 0 < s+√(s^2+2*b*E) := by positivity
    have hz := sq_sqrt (show 0 ≤ s^2+2*b*E by positivity)
    have h : s+b*(2*E/(s+√(s^2+2*b*E))) = √(s^2+2*b*E) := by
      rw [← mul_div_assoc, add_div_eq_mul_add_div _ _ hd.ne', div_eq_iff hd.ne']
      linarith
    refine ⟨by positivity, ?_⟩
    rw [h, max_eq_left (sqrt_nonneg _), max_eq_left hs, hz, div_eq_iff (by positivity : 2*b ≠ 0)]
    ring
  next hs =>
    have hn : 0 < -s := by linarith
    have h : s + b*(-s/b+√(2*E/b)) = b*√(2*E/b) := by field_simp; ring
    refine ⟨by positivity, ?_⟩
    rw [h, max_eq_left (by positivity), max_eq_right (by linarith : s ≤ 0),
        mul_pow, sq_sqrt (by positivity)]
    field_simp
    ring

/-- J.3. An extra thinning step preserves both the true rate and the error bound. -/
theorem min_thin {rate R L e : ℝ} (h1 : rate ≤ R) (h2 : rate ≤ L)
    (h3 : L - rate ≤ e) (h : 0 < rate) :
    0 ≤ min R L - rate ∧ min R L - rate ≤ e ∧
    R * (min R L / R) * (rate / min R L) = rate := by
  have hm := le_min h1 h2
  have hr := h.trans_le h1
  have hl := h.trans_le hm
  refine ⟨sub_nonneg.mpr hm, by linarith [min_le_right R L], ?_⟩
  field_simp

end BPS.Clock
