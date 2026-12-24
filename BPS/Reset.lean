module

public import BPS.Clock
public import BPS.Shell

/-! The reset corrector in §4.2, in Gaussian tail coordinates. -/

public section
open Real MeasureTheory Set
namespace BPS.Reset

noncomputable def kernel (σ z : ℝ) := exp (-(σ/2)*z^2)
noncomputable def tail (σ u : ℝ) := ∫ z in Ioi u, kernel σ z
noncomputable def c (σ : ℝ) := √(2*σ/π)
noncomputable def R (σ u : ℝ) :=
  if σ = 0 then 0 else 1-c σ*(exp (σ/2*u^2)*tail σ u)

theorem normed {σ : ℝ} (hp : 0 < σ) : c σ * tail σ 0 = 1 := by
  rw [c,tail]
  unfold kernel
  rw [integral_gaussian_Ioi,← mul_div_assoc,
    ← sqrt_mul (by positivity),show 2*σ/π*(π/(σ/2)) = 4 by field_simp; ring]
  rw [show √(4:ℝ) = 2 by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  norm_num

theorem zero {σ : ℝ} (hp : 0 ≤ σ) : R σ 0 = 0 := by
  rcases hp.eq_or_lt with he|he
  · simp [R,← he]
  simp [R,he.ne',normed he]

theorem tail_deriv {σ : ℝ} (hp : 0 < σ) (u : ℝ) :
    HasDerivAt (tail σ) (-kernel σ u) u := by
  have hi : Integrable (kernel σ) := integrable_exp_neg_mul_sq (half_pos hp)
  have hc : Continuous (kernel σ) := by unfold kernel; fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : tail σ = fun v => tail σ 0 - ∫ z in (0:ℝ)..v, kernel σ z := by
    funext v
    unfold tail
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hi.integrableOn (s := Ioi (0:ℝ)))
      (hi.integrableOn (s := Ioi v)),sub_sub_cancel]
  rw [he]
  exact hd.const_sub _

theorem ode {σ : ℝ} (hp : 0 ≤ σ) (u : ℝ) :
    HasDerivAt (R σ) (c σ - σ*u*(1-R σ u)) u := by
  rcases hp.eq_or_lt with he|he
  · subst σ
    unfold R
    simpa [c] using hasDerivAt_const u (0:ℝ)
  have hd : HasDerivAt (fun t => exp (σ/2*t^2)) (exp (σ/2*u^2)*(σ*u)) u := by
    convert ((hasDerivAt_pow 2 u).const_mul (σ/2)).exp using 1
    ring
  have hf := (((hd.mul (tail_deriv he u)).const_mul (c σ)).const_sub 1)
  simp only [R,he.ne',↓reduceIte]
  have hi : exp (σ/2*u^2) * kernel σ u = 1 := by
    rw [kernel,← exp_add,neg_mul,add_neg_cancel,exp_zero]
  rw [mul_neg,hi] at hf
  convert hf using 1
  · funext v
    simp [R,he.ne']
  · ring

theorem bound {σ u : ℝ} (hp : 0 ≤ σ) (hu : 0 ≤ u) : R σ u ∈ Icc (0:ℝ) 1 := by
  rcases hp.eq_or_lt with he|he
  · simp [← he,R]
  have hc : 0 ≤ c σ := sqrt_nonneg _
  have hi : Integrable (kernel σ) := integrable_exp_neg_mul_sq (half_pos he)
  have hh : 0 ≤ tail σ u := integral_nonneg fun _ => (exp_pos _).le
  have hl : exp (σ/2*u^2)*tail σ u ≤ tail σ 0 := by
    have hs : tail σ 0 = ∫ z in Ioi u, kernel σ (z-u) := by
      have e : (fun z => (Ioi u).indicator (fun z => kernel σ (z-u)) z) =
          fun z => (Ioi (0:ℝ)).indicator (kernel σ) (z-u) := by
        funext z
        simp only [indicator,mem_Ioi,sub_pos]
      rw [← integral_indicator measurableSet_Ioi,e,integral_sub_right_eq_self,
        integral_indicator measurableSet_Ioi,tail]
    rw [hs,tail,← integral_const_mul]
    have hi' : Integrable (fun z => kernel σ (z-u)) :=
      Integrable.of_integral_ne_zero (by
        rw [integral_sub_right_eq_self]
        unfold kernel
        rw [integral_gaussian]
        positivity)
    apply setIntegral_mono_on (hi.integrableOn.const_mul _) hi'.integrableOn measurableSet_Ioi
    intro z hz
    change exp (σ/2*u^2)*kernel σ z ≤ kernel σ (z-u)
    rw [kernel,kernel,← exp_add,exp_le_exp]
    linarith only [mul_nonneg (mul_nonneg hp hu) (sub_nonneg.mpr (le_of_lt hz))]
  simp only [mem_Icc,R,he.ne',↓reduceIte]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hc,normed he]
  · exact sub_le_self _ (by positivity)

/-- Extended generator of rejected count plus R. -/
@[expose] noncomputable def drift (σ u err rate refresh : ℝ) :=
  err + deriv (R σ) u - (err+rate+refresh)*R σ u

theorem drift_bound {ρ v u err rate refresh : ℝ}
    (hr : 0 ≤ ρ) (hv : 0 ≤ v) (hu : 0 ≤ u) (he : err ≤ ρ*v^2*u)
    (hb : 0 ≤ rate) (hg : 0 ≤ refresh) :
    drift (ρ*v^2) u err rate refresh ≤ √(2*ρ/π)*v := by
  have hp := mul_nonneg hr (sq_nonneg v)
  have hh := bound hp hu
  have hc : c (ρ*v^2) = √(2*ρ/π)*v := by
    rw [c, ← mul_assoc, mul_div_right_comm,sqrt_mul (by positivity),sqrt_sq hv]
  unfold drift
  apply Envelope.reset_drift _ _ _ _ _ _ _ he hb hg hh.1 hh.2
  rw [(ode hp u).deriv,hc]
  ring

end BPS.Reset
