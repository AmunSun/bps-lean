module

public import BPS.Cost
public import BPS.OrthantScale

/-! Conditional estimates for the path example, with explicit constants. -/
@[expose] public section
open Real MeasureTheory Set
namespace BPS.Denoise

/-- Ratio to the value at zero, allowing either the exact or smoothed
edge energy g. On the positive half-line the wall has no effect. -/
noncomputable def ratio (k y : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  exp (y*t - t^2/2 - (g t - g 0) - k*(min t 0)^2/2)

variable {d y : ℝ} {g : ℝ → ℝ}

theorem denominator (hd : 16 ≤ d) (hy : 0 ≤ y)
    (hg : ∀ t, |g t - g 0| ≤ 2/√(d-1)*|t|) (k : ℝ)
    (hi : IntegrableOn (ratio k y g) (Ioi 0)) :
    1/3 < ∫ t in Ioi 0, ratio k y g t := by
  refine (Cost.face hd).trans_le ?_
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] ratio k y g :=
    ae_of_all _ fun _ => (exp_pos _).le
  refine le_trans ?_ (setIntegral_mono_set (s := Ioc (0:ℝ) 1) hi hnn
    (Filter.Eventually.of_forall fun _ hx => hx.1))
  have hc := integrableOn_const (μ := volume) (s := Ioc (0:ℝ) 1)
    (C := exp (-(1/2)-2/√(d-1))) (by simp)
  have hx := integral_mono_ae hc (hi.mono_set (Ioc_subset_Ioi_self)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hm := (le_abs_self _).trans (hg t)
    rw [abs_of_pos ht.1] at hm
    simp only [ratio,min_eq_right ht.1.le,exp_le_exp]
    nlinarith [ht.1,ht.2,mul_nonneg hy ht.1.le,
      mul_le_of_le_one_right (show 0 ≤ 2/√(d-1) by positivity) ht.2])
  simpa [Real.volume_real_Ioc] using hx

theorem outside (hd : 16 ≤ d) (hy : 0 ≤ y)
    (hg : ∀ t, |g t - g 0| ≤ 2/√(d-1)*|t|) (t : ℝ) (ht : 0 ≤ t) :
    ratio (36*d^2) y g (-t) ≤ exp 1 * Orthant.bell (18*d^2) t := by
  have hs : 2/√(d-1) ≤ 1 := by
    rw [div_le_iff₀ (sqrt_pos.mpr (by linarith)),one_mul,le_sqrt (by norm_num) (by linarith)]
    linarith
  have hm := (neg_le_abs _).trans (hg (-t))
  rw [abs_neg,abs_of_nonneg ht] at hm
  rw [ratio,min_eq_left (neg_nonpos.mpr ht),Orthant.bell,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hs ht,mul_nonneg hy ht,
    sq_nonneg (t-1),sq_nonneg (d*t)]

theorem negative (hd : 16 ≤ d) (hy : 0 ≤ y)
    (hg : ∀ t, |g t - g 0| ≤ 2/√(d-1)*|t|)
    (hi : Integrable (ratio (36*d^2) y g)) :
    (∫ t in Iic 0, ratio (36*d^2) y g t) / (∫ t, ratio (36*d^2) y g t) ≤ 3/d := by
  let f := ratio (36*d^2) y g
  have hp : 0 < d := by linarith
  have ha : 0 < 18*d^2 := by positivity
  have h₁ : (∫ t in Iic 0, f t) ≤ 1/d := by
    rw [← neg_zero (G := ℝ),← integral_comp_neg_Ioi]
    have hin : Integrable (fun t => f (-t)) := hi.comp_neg
    refine (integral_mono_ae hin.integrableOn
      (((Orthant.bell_integrable ha).const_mul (exp 1)).integrableOn) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact outside hd hy hg t ht.le
    rw [integral_const_mul,Orthant.bell_half ha]
    have hz : Orthant.Z (18*d^2) ≤ 1/(3*d) := by
      rw [Orthant.Z,sqrt_le_left (by positivity),div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg d)]
    refine (mul_le_mul exp_one_lt_d9.le hz (sqrt_nonneg _) (by norm_num)).trans ?_
    field_simp
    norm_num
  have h₂ : 1/3 < ∫ t, f t := by
    refine (denominator hd hy hg _ hi.integrableOn).trans_le ?_
    exact setIntegral_le_integral hi (ae_of_all _ fun _ => (exp_pos _).le)
  change (∫ t in Iic 0, f t) / (∫ t, f t) ≤ _
  rw [div_le_div_iff₀ (by linarith) hp]
  rw [le_div_iff₀ hp] at h₁
  linarith

/-- Integrate over the law of the other coordinates. Only the disintegration
identity is used; in particular the coordinates need not be independent. -/
theorem curvature {n : ℕ} (hd : 16 ≤ (n:ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i)
    (g : Fin n → Ω → ℝ → ℝ)
    (hg : ∀ i w t, |g i w t - g i w 0| ≤ 2/√((n:ℝ)-1)*|t|)
    (hi : ∀ i w, Integrable (ratio (36*(n:ℝ)^2) (y i) (g i w)))
    (p : Fin n → ℝ)
    (cond : ∀ i, p i = ∫ w,
      let f := ratio (36*(n:ℝ)^2) (y i) (g i w)
      (∫ t in Iic 0, f t) / (∫ t, f t) ∂μ i) :
    5*n + 36*(n:ℝ)^2 * ∑ i, p i ≤ 113*(n:ℝ)^2 := by
  have hn : 0 < (n:ℝ) := by linarith
  have hp (i) : p i ≤ 3/(n:ℝ) := by
    rw [cond]
    let f := fun w => ratio (36*(n:ℝ)^2) (y i) (g i w)
    let r := fun w => (∫ t in Iic 0, f w t) / (∫ t, f w t)
    change (∫ w, r w ∂μ i) ≤ _
    by_cases h : Integrable r (μ i)
    · simpa using integral_mono h (integrable_const (3/(n:ℝ))) (fun w =>
        negative hd (hy i) (hg i w) (hi i w))
    rw [integral_undef h]
    positivity
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne'] at he
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (n:ℝ))]

end BPS.Denoise
