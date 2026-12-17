module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Scalar spectral and energy estimates. In the LBa_w and TMa bounds, `a` denotes
the square root of the gap, unlike the parameter `a` in `Certificate.sample`. -/

public section

namespace BPS.Energy

theorem LBa_spec_half (alpha lam : ℝ) (ha : 0 < alpha) (hl : alpha ≤ lam) :
    1 / 2 ≤ lam / (alpha + lam) := by
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

theorem LBa_spec_grad (alpha lam : ℝ) (ha : 0 < alpha) (hl : 0 ≤ lam) :
    lam / (alpha + lam) ^ 2 ≤ 1 / (4 * alpha) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (alpha - lam)]

theorem LBa_spec_one (alpha lam : ℝ) (ha : 0 < alpha) (hl : 0 ≤ lam) :
    lam / (alpha + lam) ≤ 1 := by
  rw [div_le_one (by linarith)]
  linarith

theorem LBa_w_bound (a w g D1 : ℝ) (ha : 0 < a) (hD : 0 ≤ D1)
    (h : a ^ 2 * w ^ 2 + g ^ 2 ≤ g * D1) : g ≤ D1 ∧ w ≤ D1 / (2 * a) := by
  constructor
  · nlinarith [sq_nonneg (a * w)]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (g - D1 / 2), sq_nonneg (w * (2 * a) - D1)]

theorem TMa_equiv (a C : ℝ) (ha : 0 < a) (hC : 3 ≤ C) :
    (a / (16 * C)) / (4 * a) = 1 / (64 * C) ∧ 1 / (64 * C) ≤ 1 / 64 ∧
      (1 : ℝ) / 2 - 1 / 64 = 31 / 64 ∧ (1 : ℝ) / 2 + 1 / 64 = 33 / 64 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · field_simp
    ring
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

theorem TMa_coeff (a C : ℝ) (ha : 0 < a) (hC : 0 ≤ C) :
    Real.sqrt 2 * C + (4 * a * C) / (2 * a) ≤ 4 * C := by
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have e : (4 * a * C) / (2 * a) = 2 * C := by field_simp; ring
  rw [e]
  nlinarith

theorem TMa_young1 (a C x y : ℝ) (ha : 0 < a) (hC : 0 < C) :
    4 * (a / (16 * C)) * C * x * y ≤ (4 * a * C) / 2 * x ^ 2 + (a / (16 * C)) / 8 * y ^ 2 := by
  have key : (4 * a * C) / 2 * x ^ 2 + (a / (16 * C)) / 8 * y ^ 2 - 4 * (a / (16 * C)) * C * x * y
      = a / (128 * C) * (16 * C * x - y) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ a / (128 * C) * (16 * C * x - y) ^ 2 := by positivity
  linarith

theorem TMa_young2 (a C s x y : ℝ) (ha : 0 < a) (hC : 0 < C) (hs : s ^ 2 = 2 * C / a) :
    (a / (16 * C)) * s * x * y ≤ x ^ 2 + (a / (16 * C)) / 32 * y ^ 2 := by
  set e := a / (16 * C) with he
  have hes : e ^ 2 * s ^ 2 = e / 8 := by
    rw [hs, he]; field_simp; ring
  nlinarith [sq_nonneg (x - e * s * y / 2)]

theorem TMa_dissipation (a C s D0 D1 Db : ℝ) (ha : 0 < a) (hC : 3 ≤ C) (hs : s ^ 2 = 2 * C / a) :
    (11 / 32) * (a / (16 * C)) * (D0 ^ 2 + D1 ^ 2) ≤
      (4 * a * C - a / (16 * C)) * D1 ^ 2 + Db ^ 2 + (a / (16 * C)) / 2 * D0 ^ 2
        - 4 * (a / (16 * C)) * C * D1 * D0 - (a / (16 * C)) * s * Db * D0 := by
  have hC0 : 0 < C := by linarith
  have y1 := TMa_young1 a C D1 D0 ha hC0
  have y2 := TMa_young2 a C s Db D0 ha hC0 hs
  have hcoef : (11 / 32) * (a / (16 * C)) ≤ (4 * a * C) / 2 - a / (16 * C) := by
    have e1 : a / (16 * C) ≤ a / 48 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith
  have hD1 : (11 / 32) * (a / (16 * C)) * D1 ^ 2 ≤ ((4 * a * C) / 2 - a / (16 * C)) * D1 ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg D1)
  nlinarith

theorem TMa_rate (a C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    (11 / 32 : ℝ) * (64 / 33) = 2 / 3 ∧ (2 / 3) * (a / (16 * C)) = a / (24 * C) ∧
      (a / (24 * C)) / 2 = a / (48 * C) := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> field_simp <;> ring

theorem TMb_horizon (r Cacc M chi2 ep : ℝ) (hr : 0 < r) (hC : 1 ≤ Cacc) (hM : 0 ≤ M)
    (hchi : 0 ≤ chi2) (hchi2 : chi2 ≤ Cacc * (1 + M) - 1) (he : 0 < ep) :
    Real.sqrt (33 / 31) *
        Real.exp (-(r * ((1 / r) *
          Real.log (Cacc * Real.sqrt (33 / 31) * Real.sqrt (Cacc * (1 + M)) / ep)))) *
        Real.sqrt chi2 ≤ ep / Cacc := by
  have hs : 0 < Real.sqrt (33 / 31) := Real.sqrt_pos.mpr (by norm_num)
  have hq : 0 < Real.sqrt (Cacc * (1 + M)) := Real.sqrt_pos.mpr (by nlinarith)
  have hX : 0 < Cacc * Real.sqrt (33 / 31) * Real.sqrt (Cacc * (1 + M)) / ep := by positivity
  have e1 : r * ((1 / r) * Real.log (Cacc * Real.sqrt (33 / 31) * Real.sqrt (Cacc * (1 + M)) / ep))
      = Real.log (Cacc * Real.sqrt (33 / 31) * Real.sqrt (Cacc * (1 + M)) / ep) := by
    field_simp
  rw [e1, Real.exp_neg, Real.exp_log hX]
  have hp : Real.sqrt chi2 ≤ Real.sqrt (Cacc * (1 + M)) := Real.sqrt_le_sqrt (by linarith)
  have hC0 : 0 < Cacc := by linarith
  rw [inv_div]
  have e2 : Real.sqrt (33 / 31) * (ep / (Cacc * Real.sqrt (33 / 31) * Real.sqrt (Cacc * (1 + M))))
      * Real.sqrt chi2 = ep / Cacc * (Real.sqrt chi2 / Real.sqrt (Cacc * (1 + M))) := by
    field_simp
  rw [e2]
  have h3 : Real.sqrt chi2 / Real.sqrt (Cacc * (1 + M)) ≤ 1 := by
    rw [div_le_one hq]; exact hp
  have h4 : 0 ≤ ep / Cacc := by positivity
  nlinarith

theorem TMb_Cd_le (d : ℝ) (hd : 1 ≤ d) : Real.sqrt d + 2 ≤ 3 * Real.sqrt d := by
  have : 1 ≤ Real.sqrt d := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  linarith

end BPS.Energy
