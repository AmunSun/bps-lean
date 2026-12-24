module

public import BPS.Hazard

/-! Censoring the next event at a fixed remaining horizon.
The point mass at the horizon is essential in the occupation formula. -/

public section
open Set Real MeasureTheory
namespace BPS.Race

@[expose] noncomputable def upper (s B u : ℝ) := max (s+B*u) 0
@[expose] noncomputable def alive (s B γ u : ℝ) := exp (-(γ*u+Clock.hazard s B u))

theorem derivative (s B γ u : ℝ) :
    HasDerivAt (alive s B γ) (-(γ+upper s B u)*alive s B γ u) u := by
  have hc : Continuous (upper s B) := by unfold upper; fun_prop
  have hu : HasDerivAt (Clock.hazard s B) (upper s B u) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hg : HasDerivAt (fun v : ℝ => γ*v) γ u := by
    simpa using (hasDerivAt_id' u).const_mul γ
  rw [mul_comm]
  exact (hg.add hu).neg.exp

theorem continuous (s B γ : ℝ) : Continuous (alive s B γ) :=
  continuous_iff_continuousAt.mpr fun t => (derivative s B γ t).continuousAt

theorem origin (s B γ : ℝ) : alive s B γ 0 = 1 := by
  simp [alive,Clock.hazard]

/-- If D is the duration before the first event or censoring, its law on
[0,h] has density (γ + upper) alive on the open interval and an atom at h. -/
@[expose] noncomputable def censored (s B γ h : ℝ) (F : ℝ → ℝ) :=
  alive s B γ h * F h +
  ∫ u in (0:ℝ)..h, alive s B γ u * (γ + upper s B u) * F u

theorem occupation (s B γ h : ℝ) {F f : ℝ → ℝ}
    (hc : Continuous f) (hd : ∀ u, HasDerivAt F (f u) u) :
    censored s B γ h F = F 0 + ∫ u in (0:ℝ)..h, alive s B γ u * f u := by
  have hu : Continuous (upper s B) := by unfold upper; fun_prop
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hs := continuous s B γ
  have hi : Continuous (fun u => alive s B γ u * (γ + upper s B u) * F u) := by fun_prop
  have hj : Continuous (fun u => alive s B γ u * f u) := hs.mul hc
  have hp (u : ℝ) : HasDerivAt (fun v => alive s B γ v * F v)
      (alive s B γ u * f u - alive s B γ u * (γ + upper s B u)*F u) u := by
    convert (derivative s B γ u).mul (hd u) using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := h) (fun u _ => hp u)
    ((hj.intervalIntegrable _ _).sub (hi.intervalIntegrable _ _))
  rw [intervalIntegral.integral_sub (hj.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    origin,one_mul] at he
  unfold censored
  linarith only [he]

theorem total (s B γ h : ℝ) : censored s B γ h (fun _ => 1) = 1 := by
  simpa using occupation s B γ h (f := fun _ => 0) continuous_const
    (fun u => hasDerivAt_const u (1:ℝ))

/-- Weighted product rule with the terminal atom kept on the left. -/
theorem boundary (s B γ h : ℝ) {F f : ℝ → ℝ}
    (hc : Continuous f) (hd : ∀ u, HasDerivAt F (f u) u) :
    alive s B γ h * F h +
      (∫ u in (0:ℝ)..h, alive s B γ u * ((γ+upper s B u)*F u - f u)) = F 0 := by
  have hu : Continuous (upper s B) := by unfold upper; fun_prop
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hs := continuous s B γ
  have hi : Continuous (fun u => alive s B γ u * (γ + upper s B u) * F u) := by fun_prop
  have hj : Continuous (fun u => alive s B γ u * f u) := hs.mul hc
  have he := occupation s B γ h hc hd
  unfold censored at he
  simp_rw [mul_sub,← mul_assoc]
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
  linarith only [he]

theorem compare {s B γ h c : ℝ} (hh : 0 ≤ h) {F f g : ℝ → ℝ}
    (hc : Continuous f) (hd : ∀ u, HasDerivAt F (f u) u)
    (hg : Continuous g) (ht : c ≤ F h)
    (hj : ∀ u, 0 ≤ u → g u + f u ≤ (γ+upper s B u)*F u) :
    alive s B γ h * c + (∫ u in (0:ℝ)..h, alive s B γ u * g u) ≤ F 0 := by
  have hu : Continuous (upper s B) := by unfold upper; fun_prop
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hs := continuous s B γ
  have hi : Continuous (fun u => alive s B γ u * ((γ+upper s B u)*F u-f u)) := by fun_prop
  refine le_trans ?_ (boundary s B γ h hc hd).le
  apply add_le_add (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
  apply intervalIntegral.integral_mono_on hh ((hs.mul hg).intervalIntegrable _ _)
    (hi.intervalIntegrable _ _)
  exact fun u hu' => mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (hj u hu'.1)) (exp_pos _).le

end BPS.Race
