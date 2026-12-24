module

public import BPS.OrthantMass

/-! The two normalized orthant mass bounds of Theorem 5.1. -/

@[expose] public section
open Real MeasureTheory Set
namespace BPS.Orthant

noncomputable def Z (a : ℝ) := √(π/(2*a))
noncomputable def cut := √(2*log 2)
noncomputable def gain := √(2/π) * ∫ t in (0:ℝ)..cut, 2*bell 1 t - 1

theorem bell_integrable {a : ℝ} (ha : 0 < a) : Integrable (bell a) := by
  simpa [show bell a = fun x => exp (-(a/2)*x^2) by
    funext x; unfold bell; congr 1; ring] using integrable_exp_neg_mul_sq (half_pos ha)

theorem bell_half {a : ℝ} (_ha : 0 < a) : (∫ t in Ioi 0, bell a t) = Z a := by
  have h : bell a = fun x => exp (-(a/2)*x^2) := by
    funext x; unfold bell; congr 1; ring
  rw [h,integral_gaussian_Ioi,Z,show π / (a/2) = 4*(π/(2*a)) by ring,
    sqrt_mul (by norm_num)]
  norm_num [show √(4:ℝ) = 2 by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]

theorem scale_gain {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Z a * (1 + gain / √(b/a)) ≤ ∫ t in Ioi 0, factor a b t := by
  let r := cut/√b
  have hr : 0 ≤ r := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hi := (bell_integrable ha).sup ((bell_integrable hb).const_mul 2)
  have hi' : Integrable (factor a b) := hi
  have hd := hi'.sub (bell_integrable ha)
  have hnn : ∀ t, 0 ≤ factor a b t - bell a t := fun _ => sub_nonneg.mpr (le_max_left _ _)
  have h₁ : (∫ t in (0:ℝ)..r, 2*bell b t - 1) ≤
      (∫ t in Ioi 0, factor a b t) - Z a := by
    rw [← bell_half ha,← integral_sub hi'.integrableOn (bell_integrable ha).integrableOn,
      intervalIntegral.integral_of_le hr]
    refine le_trans ?_ (setIntegral_mono_set hd.integrableOn
      (ae_of_all _ hnn) (Filter.Eventually.of_forall fun x (hx : x ∈ Ioc (0:ℝ) r) => hx.1))
    refine integral_mono (show IntegrableOn (fun t => 2*bell b t-1) (Ioc 0 r) volume from
      (Continuous.integrableOn_Icc (by unfold bell; fun_prop)).mono_set Ioc_subset_Icc_self)
      hd.integrableOn (fun t => ?_)
    exact sub_le_sub (le_max_right _ _) (exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (sq_nonneg t)]))
  have h₂ := intervalIntegral.integral_comp_mul_left (a := 0) (b := r)
    (fun t => 2*bell 1 t-1) (sqrt_pos.mpr hb).ne'
  have he : (fun t => 2*bell 1 (√b*t)-1) = fun t => 2*bell b t-1 := by
    funext t; simp [bell,mul_pow,sq_sqrt hb.le]
  rw [he,mul_zero,show √b*r = cut by exact mul_div_cancel₀ _ (sqrt_pos.mpr hb).ne',
    smul_eq_mul] at h₂
  have h₃ : Z a * √(2/π) = (√a)⁻¹ := by
    rw [Z,← sqrt_mul (by positivity),show π/(2*a)*(2/π) = a⁻¹ by
      field_simp, sqrt_inv]
  rw [h₂] at h₁
  rw [gain,mul_add,mul_one,← mul_div_assoc,← mul_assoc,h₃,sqrt_div hb.le]
  have h₄ : ∀ x : ℝ, (√a)⁻¹*x/(√b/√a) = (√b)⁻¹*x := by
    intro x
    field_simp
  rw [h₄]
  linarith

variable {d : ℕ} {a b : ℝ} {U : (Fin d → ℝ) → ℝ}

theorem gain_nonneg : 0 ≤ gain := by
  have hh := log_pos (show (1:ℝ) < 2 by norm_num)
  apply mul_nonneg (sqrt_nonneg _)
  apply intervalIntegral.integral_nonneg (show 0 ≤ cut from sqrt_nonneg _)
  intro t ht
  have hl := pow_le_pow_left₀ ht.1 ht.2 2
  change t^2 ≤ (√(2*log 2))^2 at hl
  rw [sq_sqrt (by positivity)] at hl
  have he : exp (-(1*t^2/2)) ≥ exp (-log 2) := exp_le_exp.mpr (by linarith)
  rw [exp_neg (log 2),exp_log (by norm_num : (0:ℝ) < 2)] at he
  unfold bell
  linarith

theorem unrestricted (ha : 0 < a) (hb : 0 < b)
    (hi : Integrable (fun x => exp (-U x)))
    (dom : ∀ x : Fin d → ℝ, (∀ j, 0 ≤ x j) → U x ≤ ∑ j, a*(x j)^2/2)
    (mid : ∀ (i : Fin d) x, U x + U (flip i x) ≤ 2*(U (Function.update x i 0) + b*(x i)^2/2))
    :
    (1 + gain / √(b/a))^d ≤ (∫ x, exp (-U x)) / (Z a)^d := by
  rw [le_div_iff₀ (show 0 < (Z a)^d by unfold Z; positivity),mul_comm,← mul_pow]
  have hc := gain_nonneg
  refine (pow_le_pow_left₀ (by unfold Z; positivity) (scale_gain ha hb) d).trans
    (mass hi (fun x => (exp_pos _).le) ?_ ?_)
  · intro i _ x
    have h := pair (mid i x)
    rw [neg_add,exp_add] at h
    unfold bell
    linarith
  · intro x hx
    simp only [bell,← Real.exp_sum,Finset.sum_neg_distrib]
    exact exp_le_exp.mpr (neg_le_neg (dom x hx))

/-- Invert the d-th power without replacing the sharper constant by
the linear Bernoulli estimate. -/
theorem invert {κ c M : ℝ} (hd : d ≠ 0) (hk : 0 < κ) (hc : 0 < c)
    (h : (1+c/√κ)^d ≤ M) : (c / (M^((d:ℝ)⁻¹) - 1))^2 ≤ κ := by
  have ht := rpow_le_rpow (by positivity) h (show 0 ≤ (d:ℝ)⁻¹ by positivity)
  rw [pow_rpow_inv_natCast (by positivity) hd] at ht
  have hm : 0 < M^((d:ℝ)⁻¹) - 1 := by linarith [show 0 < c/√κ by positivity]
  have he : c/√κ ≤ M^((d:ℝ)⁻¹) - 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at he
  have hl : c / (M^((d:ℝ)⁻¹) - 1) ≤ √κ := (div_le_iff₀ hm).mpr (by linarith)
  simpa [sq_sqrt hk.le] using pow_le_pow_left₀ (by positivity) hl 2

noncomputable def twoSides (a b x : ℝ) :=
  if 0 < x then bell a x else bell b x

theorem twoSides_mass (ha : 0 < a) (hb : 0 < b) :
    (∫ t, twoSides a b t) = Z a + Z b := by
  have h : twoSides a b = fun t =>
      (Ioi (0:ℝ)).indicator (bell a) t + (Iic (0:ℝ)).indicator (bell b) t := by
    funext t
    by_cases ht : 0 < t
    · simp [twoSides,ht,indicator,not_le.mpr ht]
    simp [twoSides,ht,indicator,le_of_not_gt ht]
  have he : (∫ t in Iic 0, bell b t) = Z b := by
    have hneg := integral_comp_neg_Ioi 0 (bell b)
    simpa [bell] using hneg.symm.trans (by simpa [bell] using bell_half hb)
  rw [h,integral_add ((bell_integrable ha).indicator measurableSet_Ioi)
    ((bell_integrable hb).indicator measurableSet_Iic),integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Iic,bell_half ha,he]

theorem signed_mass (ha : 0 < a) (hb : 0 < b)
    (hi : Integrable (fun x => exp (-U x)))
    (dom : ∀ x, U x ≤ ∑ j, (if 0 < x j then a else b)*(x j)^2/2) :
    (1 + 1 / √(b/a))^d ≤ (∫ x, exp (-U x)) / (Z a)^d := by
  have hle (x : Fin d → ℝ) : (∏ j, twoSides a b (x j)) ≤ exp (-U x) := by
    have eq (t) : twoSides a b t = exp (-((if 0 < t then a else b)*t^2/2)) := by
      unfold twoSides bell; split <;> rfl
    simp_rw [eq,← exp_sum,Finset.sum_neg_distrib]
    exact exp_le_exp.mpr (neg_le_neg (dom x))
  have hg : Measurable (twoSides a b) := by
    unfold twoSides bell
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (by fun_prop) (by fun_prop)
  have hint : Integrable (fun x : Fin d → ℝ => ∏ j, twoSides a b (x j)) := by
    have hmeas : Measurable (fun x : Fin d → ℝ => ∏ j, twoSides a b (x j)) := by fun_prop
    apply hi.mono' hmeas.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun j _ => by
        unfold twoSides bell; split <;> positivity))]
      exact hle x
  have he := integral_mono hint hi hle
  rw [integral_fintype_prod_volume_eq_pow (twoSides a b),Fintype.card_fin,twoSides_mass ha hb] at he
  have hr : Z a / √(b/a) = Z b := by
    rw [Z,Z,← sqrt_div (by positivity),show π/(2*a)/(b/a) = π/(2*b) by field_simp]
  rw [le_div_iff₀ (show 0 < (Z a)^d by unfold Z; positivity),mul_comm,← mul_pow,
    mul_add,mul_one,← mul_div_assoc,mul_one,hr]
  exact he

/-- Both bounds from the descent inequality, in Euclidean coordinates. -/
theorem barrier_mass (ha : 0 < a) (hb : 0 < b)
    (hi : Integrable (fun x => exp (-U x)))
    (dom : ∀ x : Fin d → ℝ, (∀ j, 0 ≤ x j) → U x ≤ ∑ j, a*(x j)^2/2)
    (G : (Fin d → ℝ) → Fin d → ℝ)
    (desc : ∀ x y, U y ≤ U x + ∑ j, (G x j*(y j-x j) + b*(y j-x j)^2/2)) :
    let M := (∫ x, exp (-U x)) / (Z a)^d
    (1 + gain / √(b/a))^d ≤ M ∧
    ((∀ x, (∀ j, 0 ≤ x j) → ∀ j, x j = 0 → 0 ≤ G x j) → (1+1/√(b/a))^d ≤ M) := by
  constructor
  · apply unrestricted ha hb hi dom
    intro i x
    let z := Function.update x i 0
    have H (y : Fin d → ℝ) (hy : ∀ j, j ≠ i → y j = x j) :
        U y ≤ U z + (G z i*y i + b*(y i)^2/2) := by
      refine (desc z y).trans_eq ?_
      rw [Finset.sum_eq_single i]
      · simp [z]
      · intro j _ hj
        simp [z,Function.update_of_ne hj,hy j hj]
      · simp
    have h₁ := H x (fun _ _ => rfl)
    have h₂ := H (flip i x) (fun j hj => by simp [flip,hj])
    rw [show flip i x i = -x i by simp [flip]] at h₂
    change U x + U (flip i x) ≤ 2*(U z + b*(x i)^2/2)
    linarith
  · intro sign
    apply signed_mass ha hb hi
    intro x
    let y := fun j => max (x j) 0
    have hy (j) : 0 ≤ y j := le_max_right _ _
    refine (desc y x).trans ((add_le_add_left (dom y hy) _).trans ?_)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : 0 < x j
    · simp [y,h,max_eq_left h.le]
    have hz : y j = 0 := max_eq_right (le_of_not_gt h)
    simp only [hz,h,ite_false]
    have hl := mul_nonpos_of_nonneg_of_nonpos (sign y hy j hz) (le_of_not_gt h)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,zero_add,sub_zero]
    linarith

end BPS.Orthant
