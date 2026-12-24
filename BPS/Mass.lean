module

public import BPS.Reduction
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A tangent bound, explicit Gaussian estimates and the mass-to-acceptance reduction. -/

public section

namespace BPS.Mass
open Real MeasureTheory Set

/-- B.2. From log-concavity and the first variation to the global tangent bound. -/
theorem horizontal {φ : ℝ → ℝ} {P r : ℝ} (hφ : ∀ s, 0 ≤ s → 0 < φ s)
    (hc : ConcaveOn ℝ (Ici 0) (fun s => log (φ s)))
    (hd : HasDerivWithinAt (fun s => log (φ s)) P (Ioi 0) 0)
    (hr : 0 ≤ r) : φ r ≤ φ 0 * exp (r*P) := by
  rcases hr.eq_or_lt with h|h
  · simp [← h]
  have hs := hc.slope_le_of_hasDerivWithinAt_Ioi (show (0:ℝ) ∈ Ici 0 from le_rfl) hr h hd
  rw [slope_def_field, sub_zero, div_le_iff₀ h] at hs
  rw [← log_le_log_iff (hφ r hr) (mul_pos (hφ 0 le_rfl) (exp_pos _)),
    log_mul (hφ 0 le_rfl).ne' (exp_pos _).ne', log_exp]
  linarith

/-- B.4 with α' = 0. Do not evaluate 1/0 as a real number in Lean. -/
theorem zero_curvature {P : ℝ} (hp : 0 < P) :
    let η := 1/(4*P^2)
    0 < η ∧ 1/η = 4*P^2 ∧ √η * P = 1/2 := by
  dsimp
  refine ⟨by positivity, by simp, ?_⟩
  rw [sqrt_div (by norm_num), sqrt_one, sqrt_mul (by norm_num), sqrt_sq hp.le]
  norm_num
  field_simp
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4), sqrt_nonneg (4:ℝ)]

theorem exp_small : exp (1/8) < 1.1332 := by
  have h : exp (1/8)^8 < (1.1332:ℝ)^8 := by
    rw [← exp_nat_mul]
    norm_num
    linarith [exp_one_lt_d9]
  by_contra! hc
  exact h.not_ge (pow_le_pow_left₀ (by norm_num) hc 8)

/-- √(2π) Φ(b), written as a half-Gaussian integral and a short interval. -/
@[expose] noncomputable def scaledCDF (b : ℝ) :=
  √(π/2) + ∫ x in Ioc (0:ℝ) b, exp (-(x^2)/2)

theorem scaledCDF_bound {b : ℝ} (h : 0 ≤ b) : scaledCDF b ≤ 1.254 + b := by
  have hp : √(π/2) ≤ 1.254 := by
    rw [sqrt_le_left (by norm_num)]
    linarith [pi_lt_d4]
  apply add_le_add hp
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0:ℝ) b)
    (f := fun x => exp (-(x^2)/2)) (C := 1) (by simp)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
      nlinarith [sq_nonneg x])
  apply (le_abs_self _).trans
  simpa [Real.norm_eq_abs, Measure.real,h] using hi

/-- B.3. A coarser certified numerical bound already suffices for the mass budget. -/
theorem shell_lt_two {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1/2) :
    1 + b * exp (b^2/2) * scaledCDF b < 2 := by
  have he : exp (b^2/2) ≤ 1.1332 :=
    (exp_le_exp.mpr (by nlinarith : b^2/2 ≤ 1/8)).trans exp_small.le
  have hc : scaledCDF b ≤ 1.754 := by linarith [scaledCDF_bound h0]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul h1 he (exp_pos _).le (by norm_num)) (show (0:ℝ) ≤ 1.754 by norm_num)
  linarith only [h, mul_le_mul_of_nonneg_left hc (show 0 ≤ b * exp (b^2/2) by positivity)]

/-- B.4 with a first-block loss Δ. The radial integral comparison is explicit. -/
theorem acceptance {b Z S U Δ : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1/2)
    (hz : 0 < Z) (hu : 0 < U) (hf : U ≤ exp Δ * S)
    (hs : S/Z ≤ 1 + b * exp (b^2/2) * scaledCDF b) :
    1/(2*exp Δ) ≤ Z/U := by
  have h := (div_lt_iff₀ hz).mp (hs.trans_lt (shell_lt_two h0 h1))
  rw [div_le_div_iff₀ (by positivity) hu]
  linarith [mul_lt_mul_of_pos_left h (exp_pos Δ)]

end BPS.Mass
