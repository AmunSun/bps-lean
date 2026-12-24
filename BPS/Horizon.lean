module

public import BPS.Parity
public import BPS.Cost

/-! Explicit dimension, accuracy and warm-start dependence of the centered horizon. -/

public section
open Real
namespace BPS.Parity

@[expose] noncomputable def cap : ℝ := 2*√(exp 1)
@[expose] noncomputable def accuracy (ε : ℝ) := min ε (1/2)
@[expose] noncomputable def logFactor (M ε : ℝ) := 1 + log ((1+M)/ε)
@[expose] noncomputable def duration (d a M ε : ℝ) :=
  horizon d M (variance cap (accuracy ε)) (accuracy ε) / √a

theorem cap_bounds : 1 ≤ cap ∧ cap ≤ 4 := by
  have h1 : 1 ≤ √(exp 1) := by
    rw [le_sqrt (by norm_num) (exp_pos _).le]
    linarith [exp_one_gt_d9]
  have h2 : √(exp 1) ≤ 2 := by
    rw [sqrt_le_left (by norm_num)]
    linarith [exp_one_lt_d9]
  unfold cap
  constructor <;> linarith

theorem variance_bounds {ξ : ℝ} (h : 0 ≤ ξ) (hu : ξ ≤ 1/2) :
    0 ≤ variance cap ξ ∧ variance cap ξ ≤ 2 := by
  obtain ⟨h1,h2⟩ := cap_bounds
  have hx : ξ^2 ≤ 1/4 := by nlinarith
  unfold variance
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg ξ)]
  · nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h1)]

theorem log_lower {M ε : ℝ} (hm : 0 ≤ M) (he : 0 < ε) (he' : ε < 1) :
    1 ≤ logFactor M ε := by
  have h : 1 ≤ (1+M)/ε := (le_div_iff₀ he).mpr (by linarith)
  exact le_add_of_nonneg_right (log_nonneg h)

theorem inverse_rate {d : ℝ} (hd : 1 ≤ d) :
    1 / rate d ≤ 12 * √d := by
  have h1 : 1 ≤ √d := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
  have h2 : √(2:ℝ) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have h3 : √(8/π) ≤ 2 := by
    rw [sqrt_le_left (by norm_num), div_le_iff₀ pi_pos]
    linarith [pi_gt_three]
  unfold rate transport bounce
  rw [one_div_one_div, sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1+√d by positivity),
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1+√d by positivity)]

/-- The covering interval includes T=0. The constant 192 is only for the
order bound; the actual time still uses the centered logarithm in the paper. -/
theorem covering {M₀ M d a ε : ℝ} (hm : 0 ≤ M₀) (hm' : 0 ≤ M)
    (htransfer : M ≤ cap*(1+M₀)-1) (hd : 1 ≤ d) (ha : 0 < a)
    (he : 0 < ε) (he' : ε < 1) :
    max (duration d a M ε) (√(d/a)*logFactor M₀ ε) ≤ 192*√(d/a)*logFactor M₀ ε := by
  let ξ := accuracy ε
  let V := variance cap ξ
  let L := logFactor M₀ ε
  have hξ : 0 < ξ := lt_min he (by norm_num)
  have hξ' : ξ ≤ 1/2 := min_le_right _ _
  have hl : 1 ≤ L := log_lower hm he he'
  have hl' : 0 ≤ L := by linarith
  have hr := (parameters hd).1
  have hu := (parameters hd).2.1
  have hs : 2*rate d ^ 2 ≤ 1/8 := by nlinarith
  have hv : 0 ≤ V ∧ V ≤ 2 := variance_bounds hξ.le hξ'
  have hm4 : M ≤ 4*(1+M₀) := by
    linarith [mul_le_mul_of_nonneg_right cap_bounds.2 (show 0 ≤ 1+M₀ by positivity)]
  have hamp : amplitude d M V ≤ 8*(1+M₀) := by
    rw [amplitude, sqrt_le_left (by positivity), div_le_iff₀ (by linarith : 0 < 1-2*rate d ^ 2)]
    have h1 := mul_le_mul (show 1+2*rate d ^ 2 ≤ 2 by linarith) hm4 hm' (by positivity)
    have h2 := mul_le_mul h1 hv.2 hv.1 (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-2*rate d ^ 2 by linarith)
      (sq_nonneg (8*(1+M₀)))
    nlinarith only [h2, h3, hm, sq_nonneg M₀]
  have hlog : max 0 (log (amplitude d M V / ξ)) ≤ 16*L := by
    refine max_le (by positivity) ?_
    have hx : ε ≤ 2*ξ := by
      unfold ξ accuracy
      rcases le_total ε (1/2) with h|h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have heq : amplitude d M V / ξ ≤ 16*((1+M₀)/ε) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hξ he]
      linarith only [mul_le_mul_of_nonneg_right hamp he.le,
        mul_le_mul_of_nonneg_left hx (show 0 ≤ 1+M₀ by positivity)]
    have hn : 0 ≤ amplitude d M V / ξ := div_nonneg (sqrt_nonneg _) hξ.le
    rcases hn.eq_or_lt with hz|hp
    · rw [← hz, log_zero]; positivity
    have hu' := log_le_log hp heq
    rw [log_mul (by norm_num) (by positivity)] at hu'
    unfold L logFactor at *
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  have ht : horizon d M V ξ ≤ 192*√d*L := by
    unfold horizon
    rw [div_eq_mul_one_div]
    have h := mul_le_mul hlog (inverse_rate hd) (by positivity) (by positivity)
    linarith only [h]
  change max (horizon d M V ξ / √a) (√(d/a)*L) ≤ 192*√(d/a)*L
  rw [sqrt_div (by linarith : 0 ≤ d)]
  apply max_le
  · convert div_le_div_of_nonneg_right ht (sqrt_nonneg a) using 1
    ring
  · linarith only [show 0 ≤ √d / √a * L by positivity]

end BPS.Parity
