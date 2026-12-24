module

public import BPS.Thinning

/-! General upper rates, including zero refresh. We work with nonnegative
integrals so that no finiteness assumption on an event count is needed. -/

@[expose] public section
open Real Set MeasureTheory
open scoped ENNReal

namespace BPS.GeneralRate

/-- Remainder of the correction at an arbitrary age. -/
noncomputable def left (ρ v u : ℝ) := ENNReal.ofReal (1 - Reset.R ρ (v*u))

noncomputable def used (ρ v u : ℝ) := ENNReal.ofReal (Reset.R ρ (v*u))

theorem split {ρ v u : ℝ} (hr : 0 ≤ ρ) (hv : 0 ≤ v) (hu : 0 ≤ u) :
    left ρ v u + used ρ v u = 1 := by
  have h := Reset.bound hr (mul_nonneg hv hu)
  rw [left,used,← ENNReal.ofReal_add (sub_nonneg.mpr h.2) h.1,sub_add_cancel,ENNReal.ofReal_one]

/-- A pathwise inequality on a single segment. No continuity of the
upper rate is required. The terminal correction is retained even on a
censored segment or at a genuine event. -/
theorem segment {ρ v h : ℝ} (hr : 0 ≤ ρ) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (δ : ℝ → ℝ) (bound : ∀ u ∈ Ioc 0 h, δ u ≤ ρ*v^2*u) :
    (∫⁻ u in Ioc 0 h, ENNReal.ofReal (δ u) * left ρ v u) + used ρ v h ≤
      ENNReal.ofReal (√(2*ρ/π)) * ENNReal.ofReal (v*h) := by
  let σ := ρ*v^2
  have hs : 0 ≤ σ := mul_nonneg hr (sq_nonneg v)
  let F := fun u => σ*u*(1-Reset.R ρ (v*u))
  have hc : Continuous (Reset.R ρ) :=
    continuous_iff_continuousAt.mpr fun u => (Reset.ode hr u).continuousAt
  have hf : Continuous F := by unfold F; fun_prop
  have hp (u) (hu : u ∈ Ioc 0 h) : 0 ≤ F u :=
    mul_nonneg (mul_nonneg hs hu.1.le) (sub_nonneg.mpr (Reset.bound hr (mul_nonneg hv hu.1.le)).2)
  have hi := (hf.intervalIntegrable (μ := volume) 0 h).1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 h)] F :=
    (ae_restrict_mem measurableSet_Ioc).mono hp
  have hd (u : ℝ) : HasDerivAt (fun z => Reset.R ρ (v*z))
      (Reset.c ρ*v - F u) u := by
    have hv' : HasDerivAt (fun z : ℝ => v*z) v u := by
      simpa using (hasDerivAt_id' u).const_mul v
    convert (Reset.ode hr (v*u)).comp u hv' using 1
    · rfl
    unfold F σ
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
    (fun u _ => hd u)
    ((intervalIntegrable_const (c := Reset.c ρ*v)).sub (hf.intervalIntegrable _ _))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_zero,Reset.zero hr,sub_zero,
    intervalIntegral.integral_of_le hh] at he
  have hle : (∫⁻ u in Ioc 0 h, ENNReal.ofReal (δ u) * left ρ v u) ≤
      ENNReal.ofReal (∫ u in Ioc 0 h, F u) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    change ENNReal.ofReal (δ u) * ENNReal.ofReal (1-Reset.R ρ (v*u)) ≤
      ENNReal.ofReal (σ*u*(1-Reset.R ρ (v*u)))
    rw [ENNReal.ofReal_mul (mul_nonneg hs hu.1.le)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (bound u hu)) _
  refine (add_le_add_left hle _).trans ?_
  rw [used,← ENNReal.ofReal_add (integral_nonneg_of_ae hnn) (Reset.bound hr (mul_nonneg hv hh)).1,
    ← ENNReal.ofReal_mul (sqrt_nonneg _)]
  have hcρ : Reset.c ρ ≤ √(2*ρ/π) := by
    have hx := Reset.drift_bound (rate := 0) (refresh := 0) hr (show (0:ℝ) ≤ 1 by norm_num) le_rfl
      (show (0:ℝ) ≤ ρ*1^2*0 by simp) le_rfl le_rfl
    simpa [Reset.drift,(Reset.ode hr 0).deriv] using hx
  apply ENNReal.ofReal_le_ofReal
  change (∫ u in Ioc 0 h, F u) + Reset.R ρ (v*h) ≤ _
  change h*(Reset.c ρ*v) - (∫ u in Ioc 0 h, F u) = Reset.R ρ (v*h) at he
  linarith only [he,mul_le_mul_of_nonneg_right hcρ (mul_nonneg hv hh)]

end BPS.GeneralRate
