module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! Scalar reductions for smoothing, geometry and the pilot threshold. -/

public section

namespace BPS.Reduction

theorem r0_convex_pullback {r r0 V_mid V_z : ℝ}
    (hr : 0 ≤ r) (hr0 : 0 < r0) (hVmid : 0 ≤ V_mid)
    (hconv : V_mid ≤ (r0 / (r + r0)) * V_z + (r / (r + r0))) :
    V_mid - r / r0 ≤ V_z := by
  have hden : 0 < r + r0 := by linarith
  have h1 : (r + r0) * V_mid ≤ r0 * V_z + r := by
    have := mul_le_mul_of_nonneg_left hconv hden.le
    have hcancel1 : (r + r0) * (r0 / (r + r0) * V_z + r / (r + r0)) = r0 * V_z + r := by
      field_simp
    linarith
  have h2 : r0 * V_mid - r ≤ r0 * V_z := by nlinarith
  have h3 : V_mid - r / r0 = (r0 * V_mid - r) / r0 := by field_simp
  rw [h3]
  exact (div_le_iff₀ hr0).mpr (by linarith)

theorem r0_jacobian_exp_bound {r r0 : ℝ} (d : ℕ) (hr : 0 ≤ r) (hr0 : 0 < r0) :
    (1 + r / r0) ^ d * Real.exp (r / r0) ≤ Real.exp (((d : ℝ) + 1) / r0 * r) := by
  have h1 : 1 + r / r0 ≤ Real.exp (r / r0) := by linarith [Real.add_one_le_exp (r / r0)]
  have hpow : (1 + r / r0) ^ d ≤ Real.exp (r / r0) ^ d :=
    pow_le_pow_left₀ (by positivity) h1 d
  calc
    (1 + r / r0) ^ d * Real.exp (r / r0)
        ≤ Real.exp (r / r0) ^ d * Real.exp (r / r0) := by
          exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp ((d : ℝ) * (r / r0)) * Real.exp (r / r0) := by
          rw [← Real.exp_nat_mul]
    _ = Real.exp (((d : ℝ) + 1) / r0 * r) := by
          rw [← Real.exp_add]; congr 1; ring

theorem peeled_prox_completion_of_squares {αg ηg u2 w2 uw : ℝ}
    (hη : 0 < ηg) (hc : 0 < 1 - αg * ηg) :
    -(αg / 2) * u2 + (1 / (2 * ηg)) * (u2 - 2 * uw + w2) =
      (1 / (2 * (ηg / (1 - αg * ηg)))) *
        (u2 - (2 / (1 - αg * ηg)) * uw + (1 / (1 - αg * ηg) ^ 2) * w2) -
      (αg / (2 * (1 - αg * ηg))) * w2 := by
  have hη_ne : ηg ≠ 0 := ne_of_gt hη
  have hc_ne : 1 - αg * ηg ≠ 0 := ne_of_gt hc
  field_simp
  ring

theorem peeled_value_equivalence {αg ηg p2 w2 pw : ℝ}
    (hη : 0 < ηg) (hc : 0 < 1 - αg * ηg) :
    (1 / (2 * (ηg / (1 - αg * ηg)))) *
        (p2 - (2 / (1 - αg * ηg)) * pw + (1 / (1 - αg * ηg) ^ 2) * w2) -
      (αg ^ 2 * ηg / (2 * (1 - αg * ηg))) * w2 =
      (αg / 2) * w2 - (αg / 2) * p2 + (1 / (2 * ηg)) * (p2 - 2 * pw + w2) := by
  have h1 := peeled_prox_completion_of_squares (αg := αg) (ηg := ηg) (u2 := p2) (w2 := w2) (uw := pw) hη hc
  have hc_ne : 1 - αg * ηg ≠ 0 := ne_of_gt hc
  have h2 : (αg / 2) * w2 - (αg / (2 * (1 - αg * ηg))) * w2 =
      -((αg ^ 2 * ηg / (2 * (1 - αg * ηg))) * w2) := by
    field_simp
    ring
  linarith

theorem peeled_smoothness_and_tau_bounds {αg P : ℝ} (hα : 0 < αg) (hP : 0 < P) :
    let ηg := min (1 / (4 * P ^ 2)) (1 / (2 * αg))
    let c := 1 - αg * ηg
    let τ := ηg / c
    0 < ηg ∧ (1 / 2 : ℝ) ≤ c ∧ c < 1 ∧ ηg < τ ∧ τ ≤ 2 * ηg ∧
      αg + 1 / ηg ≤ 4 * P ^ 2 + 3 * αg ∧ Real.sqrt ηg * P ≤ 1 / 2 := by
  dsimp only
  set ηg := min (1 / (4 * P ^ 2)) (1 / (2 * αg))
  have hη1 : 0 < 1 / (4 * P ^ 2) := by positivity
  have hη2 : 0 < 1 / (2 * αg) := by positivity
  have hη_pos : 0 < ηg := lt_min hη1 hη2
  have hη_le_P : ηg ≤ 1 / (4 * P ^ 2) := min_le_left _ _
  have hη_le_α : ηg ≤ 1 / (2 * αg) := min_le_right _ _
  have hαη_pos : 0 < αg * ηg := mul_pos hα hη_pos
  have hαη_le : αg * ηg ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hη_le_α hα.le
    have hsimp : αg * (1 / (2 * αg)) = 1 / 2 := by field_simp
    linarith
  have hc_ge : (1 / 2 : ℝ) ≤ 1 - αg * ηg := by linarith
  have hc_lt : 1 - αg * ηg < 1 := by linarith
  have hc_pos : 0 < 1 - αg * ηg := by linarith
  have hη_lt_τ : ηg < ηg / (1 - αg * ηg) := by
    rw [lt_div_iff₀ hc_pos]
    nlinarith
  have hτ_le : ηg / (1 - αg * ηg) ≤ 2 * ηg := by
    rw [div_le_iff₀ hc_pos]
    nlinarith
  have hinv_le : αg + 1 / ηg ≤ 4 * P ^ 2 + 3 * αg := by
    rcases le_total (1 / (4 * P ^ 2)) (1 / (2 * αg)) with h | h
    · have hEq : ηg = 1 / (4 * P ^ 2) := min_eq_left h
      rw [hEq]
      have h1 : 1 / (1 / (4 * P ^ 2)) = 4 * P ^ 2 := by field_simp
      linarith
    · have hEq : ηg = 1 / (2 * αg) := min_eq_right h
      rw [hEq]
      have h1 : 1 / (1 / (2 * αg)) = 2 * αg := by field_simp
      nlinarith
  have hsqrtP : Real.sqrt ηg * P ≤ 1 / 2 := by
    have hsq : (Real.sqrt ηg * P) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hη_pos.le]
      have := mul_le_mul_of_nonneg_right hη_le_P (sq_nonneg P)
      have hsimp : 1 / (4 * P ^ 2) * P ^ 2 = (1 / 2 : ℝ) ^ 2 := by field_simp; ring
      linarith
    have hnn : 0 ≤ Real.sqrt ηg * P := by positivity
    nlinarith
  exact ⟨hη_pos, hc_ge, hc_lt, hη_lt_τ, hτ_le, hinv_le, hsqrtP⟩

theorem psd_trace_ball_inradius_exact {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    let r_in := R / (p + Real.sqrt p)
    0 < r_in ∧ p * r_in + Real.sqrt p * r_in = R := by
  dsimp only
  have hdenom : 0 < p + Real.sqrt p := by positivity
  refine ⟨div_pos hR hdenom, ?_⟩
  have hne : p + Real.sqrt p ≠ 0 := ne_of_gt hdenom
  field_simp

theorem peeled_lower_bound_strong_convexity {α' αg ηg : ℝ}
    (hle : α' ≤ αg) (hη : 0 < ηg) :
    α' ≤ α' + (αg - α') / (1 + (αg - α') * ηg) ∧
      α' + (αg - α') / (1 + (αg - α') * ηg) ≤ αg := by
  have hd : 0 ≤ αg - α' := by linarith
  have hden : 1 ≤ 1 + (αg - α') * ηg := by nlinarith
  have hden_pos : 0 < 1 + (αg - α') * ηg := by linarith
  constructor
  · have : 0 ≤ (αg - α') / (1 + (αg - α') * ηg) := div_nonneg hd hden_pos.le
    linarith
  · have : (αg - α') / (1 + (αg - α') * ηg) ≤ αg - α' := by
      rw [div_le_iff₀ hden_pos]
      nlinarith
    linarith

theorem adaptive_halving_sound_and_complete {Cacc phat ptrue : ℝ}
    (hC : 0 < Cacc) (herr : |phat - ptrue| ≤ 1 / (4 * Cacc)) :
    (3 / (4 * Cacc) ≤ phat → 1 / (2 * Cacc) ≤ ptrue) ∧
    (1 / Cacc ≤ ptrue → 3 / (4 * Cacc) ≤ phat) := by
  have h1 : -(1 / (4 * Cacc)) ≤ phat - ptrue := (abs_le.mp herr).1
  have h2 : phat - ptrue ≤ 1 / (4 * Cacc) := (abs_le.mp herr).2
  have hCne : Cacc ≠ 0 := ne_of_gt hC
  have hEq1 : 3 / (4 * Cacc) - 1 / (4 * Cacc) = 1 / (2 * Cacc) := by field_simp; ring
  have hEq2 : 1 / Cacc - 1 / (4 * Cacc) = 3 / (4 * Cacc) := by field_simp; ring
  constructor <;> intro h <;> linarith

end BPS.Reduction
