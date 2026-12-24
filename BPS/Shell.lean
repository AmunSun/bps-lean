module

public import BPS.Mass
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! The radial comparison of Lemma B.3. Radii are scaled by √η. -/

public section

open MeasureTheory Set Real Filter Function
open scoped Topology
namespace BPS.Shell

@[expose] noncomputable def gauss (t : ℝ) := exp (-(1/2)*t^2)

theorem integrable_gauss : Integrable gauss :=
  integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)

theorem rayleigh (c : ℝ) : (∫ t in Ioi c, t * gauss t) = gauss c := by
  have hd (t : ℝ) : HasDerivAt (fun u => -gauss u) (t*gauss t) t := by
    unfold gauss
    convert (((hasDerivAt_pow 2 t).const_mul (-(1/2:ℝ))).exp.neg) using 1
    ring
  have ht : Tendsto (fun t => -gauss t) atTop (𝓝 (-(0:ℝ))) :=
    (tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ) < 0))).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (a := c) (fun t _ => hd t)
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).integrableOn ht

theorem half_line {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in Ioi (-b), gauss t) = Mass.scaledCDF b := by
  have h : (∫ t in Ioi 0, gauss t) = √(π/2) := by
    unfold gauss
    rw [integral_gaussian_Ioi]
    have he : π / (1/2) = 4*(π/2) := by ring
    rw [he, sqrt_mul (by norm_num)]
    rw [show √(4:ℝ) = 2 by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    ring
  have hi : (∫ t in -b..0, gauss t) = ∫ t in Ioc (0:ℝ) b, exp (-(t^2)/2) := by
    have hg : (fun t => gauss (-t)) = fun t => exp (-(t^2)/2) := by
      funext t
      unfold gauss
      congr 1
      ring
    have he := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := b) gauss
    rw [neg_zero, hg, intervalIntegral.integral_of_le hb] at he
    exact he.symm
  rw [← intervalIntegral.integral_interval_add_Ioi
    (integrable_gauss.integrableOn (s := Ioi (-b))) (integrable_gauss.integrableOn (s := Ioi 0)),
    hi, h, add_comm]
  rfl

/-- Completing the square evaluates the exact final integral, not a numerical quadrature. -/
theorem tilt {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in Ioi (0:ℝ), t * gauss t * exp (t*b)) =
      1 + b * exp (b^2/2) * Mass.scaledCDF b := by
  let f := fun t => exp (b^2/2) * (t * gauss t + b * gauss t)
  have he : (Ioi (0:ℝ)).indicator (fun t => t * gauss t * exp (t*b)) =
      fun t => (Ioi (-b)).indicator f (t-b) := by
    funext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht),
        indicator_of_mem (show t-b ∈ Ioi (-b) from by rw [mem_Ioi]; linarith)]
      dsimp [f, gauss]
      rw [mul_assoc, ← exp_add, ← add_mul, sub_add_cancel, mul_left_comm, ← exp_add]
      congr 2
      ring
    · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht),
        indicator_of_notMem (show t-b ∉ Ioi (-b) from by rw [mem_Ioi]; linarith)]
  rw [← integral_indicator measurableSet_Ioi, he, integral_sub_right_eq_self,
    integral_indicator measurableSet_Ioi]
  have hm : Integrable (fun t => t * gauss t) :=
    integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
  unfold f
  rw [integral_const_mul, integral_add hm.integrableOn (integrable_gauss.const_mul b).integrableOn,
    integral_const_mul, rayleigh, half_line hb, mul_add]
  unfold gauss
  rw [← exp_add, show b^2/2 + -(1/2)*(-b)^2 = 0 by ring, exp_zero]
  ring

variable {E : Type*} [MeasurableSpace E] {m : Measure E} [SFinite m]

/-- Horizontal slices first. A x t is the unnormalized mass density after
expansion by √η t. The exponential tangent bound ensures absolute integrability. -/
theorem horizontal {A : E → ℝ → ℝ} {b Z : ℝ}
    (hb : 0 ≤ b) (hm : Measurable (uncurry A))
    (hn : ∀ x t, 0 ≤ t → 0 ≤ A x t)
    (hi : ∀ t, 0 ≤ t → Integrable (fun x => A x t) m)
    (ht : ∀ t, 0 ≤ t → (∫ x, A x t ∂m) ≤ Z * exp (t*b)) :
    let F := fun x t => t * gauss t * A x t
    Integrable (uncurry F) (m.prod (volume.restrict (Ioi 0))) ∧
    (∫ t in Ioi (0:ℝ), ∫ x, F x t ∂m) ≤ Z*(1 + b*exp (b^2/2)*Mass.scaledCDF b) := by
  let F := fun x t => t * gauss t * A x t
  have hf : Measurable (uncurry F) :=
    (measurable_snd.mul (show Measurable (fun z : E × ℝ => gauss z.2) by unfold gauss; fun_prop)).mul hm
  have hp (x : E) (t : ℝ) (h : 0 < t) : 0 ≤ F x t :=
    mul_nonneg (mul_nonneg h.le (exp_pos _).le) (hn x t h.le)
  have hg : IntegrableOn (fun t => t * gauss t * exp (t*b)) (Ioi 0) := by
    by_contra h
    have hpos : 0 ≤ Mass.scaledCDF b := by
      unfold Mass.scaledCDF
      exact add_nonneg (sqrt_nonneg _) (integral_nonneg fun _ => (exp_pos _).le)
    have hne := tilt hb
    rw [integral_undef h] at hne
    exact (ne_of_lt (by positivity : 0 < 1 + b * exp (b^2/2) * Mass.scaledCDF b)) hne
  have hu : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ x, F x t ∂m) ≤ Z*(t * gauss t * exp (t*b)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    have ht0 : 0 < t := ht'
    unfold F
    rw [integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left (ht t ht0.le)
      (mul_nonneg ht0.le (show 0 ≤ gauss t from (exp_pos _).le))]
  have hprod : Integrable (uncurry F) (m.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      exact (hi t (le_of_lt ht')).const_mul (t * gauss t)
    · apply (hg.const_mul Z).mono' hf.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hu] with t ht' h
      simpa only [uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hp _ t ht'),
        abs_of_nonneg (integral_nonneg (μ := m) (f := fun x => F x t) fun x => hp x t ht')] using h
  refine ⟨hprod, ?_⟩
  have hh := integral_mono_ae hprod.integral_prod_right (hg.const_mul Z) hu
  rw [integral_const_mul, tilt hb] at hh
  exact hh

/-- Lemma B.3 from the horizontal tangent bound and a pointwise witness.
There is no measurability requirement on the choice of witness. -/
theorem radial {A : E → ℝ → ℝ} {g : E → ℝ} {b Z : ℝ}
    (hb : 0 ≤ b) (hz : 0 < Z) (hm : Measurable (uncurry A))
    (hn : ∀ x t, 0 ≤ t → 0 ≤ A x t)
    (hi : ∀ t, 0 ≤ t → Integrable (fun x => A x t) m)
    (ht : ∀ t, 0 ≤ t → (∫ x, A x t ∂m) ≤ Z * exp (t*b))
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hw : ∀ x, ∃ c : ℝ, 0 ≤ c ∧ ∀ t, c ≤ t → g x ≤ gauss c * A x t) :
    Integrable g m ∧ (∫ x, g x ∂m) / Z ≤ 1 + b*exp (b^2/2)*Mass.scaledCDF b := by
  obtain ⟨hf, hbnd⟩ := horizontal hb hm hn hi ht
  let F := fun x t => t * gauss t * A x t
  have hle : ∀ᵐ x ∂m, g x ≤ ∫ t in Ioi (0:ℝ), F x t := by
    filter_upwards [hf.prod_right_ae] with x hx
    obtain ⟨c,hc,hw'⟩ := hw x
    have hpos : 0 < gauss c := exp_pos _
    have hh : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ F x t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have h0 : 0 ≤ t := le_of_lt ht'
      exact mul_nonneg (mul_nonneg h0 (exp_pos _).le) (hn x t h0)
    have hci : IntegrableOn (F x) (Ioi 0) := hx
    have hsub : Ioi c ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hc
    have hkernel : Integrable (fun t => t * gauss t) :=
      integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    calc
      g x = ∫ t in Ioi c, (t * gauss t) * (g x / gauss c) := by
        rw [integral_mul_const, rayleigh, mul_div_cancel₀ _ hpos.ne']
      _ ≤ ∫ t in Ioi c, F x t := by
        refine integral_mono_ae (hkernel.mul_const _).integrableOn (hci.mono_set hsub) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
        have ht0 : c ≤ t := le_of_lt ht'
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hw' t ht0))
          (mul_nonneg (hc.trans ht0) (exp_pos _).le)
      _ ≤ ∫ t in Ioi (0:ℝ), F x t :=
        setIntegral_mono_set hci hh (Filter.Eventually.of_forall fun _ h => hsub h)
  have hgi : Integrable g m := hf.integral_prod_left.mono' hg.aestronglyMeasurable
    (by simp only [Real.norm_eq_abs, abs_of_nonneg (hg0 _), uncurry_apply_pair]; exact hle)
  refine ⟨hgi, (div_le_iff₀ hz).mpr ?_⟩
  have hu := integral_mono_ae hgi hf.integral_prod_left hle
  simp only [uncurry_apply_pair] at hu
  rw [integral_integral_swap hf] at hu
  rw [mul_comm _ Z]
  exact hu.trans hbnd

/-- The radial argument needs only a global bound on the expanded mass. -/
theorem of_growth {A : E → ℝ → ℝ} {U : E → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hm : Measurable (uncurry A))
    (hn : ∀ x t, 0 ≤ t → 0 ≤ A x t)
    (hi : ∀ t, 0 ≤ t → Integrable (fun x => A x t) m)
    (hmono : ∀ x, MonotoneOn (A x) (Ici 0))
    (hz : 0 < ∫ x, A x 0 ∂m)
    (htan : ∀ t, 0 ≤ t → (∫ x, A x t ∂m) ≤ (∫ x, A x 0 ∂m) * exp (t*b))
    (hu : Measurable U) (hl : ∀ x, A x 0 ≤ U x)
    (hw : ∀ x, ∃ c : ℝ, 0 ≤ c ∧ U x ≤ exp (1/2) * (gauss c * A x c)) :
    Integrable U m ∧ 0 < (∫ x, U x ∂m) ∧
      (∫ x, U x ∂m) ≤ 2*√(exp 1) * (∫ x, A x 0 ∂m) := by
  have hU (x : E) : 0 ≤ U x := (hn x 0 le_rfl).trans (hl x)
  let g := fun x => U x / exp (1/2)
  have hw' (x : E) : ∃ c : ℝ, 0 ≤ c ∧ ∀ t, c ≤ t → g x ≤ gauss c * A x t := by
    obtain ⟨c,hc0,hu'⟩ := hw x
    refine ⟨c,hc0,fun t ht => ?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (hmono x (mem_Ici.mpr hc0) (mem_Ici.mpr (hc0.trans ht)) ht) (show 0 ≤ gauss c from (exp_pos _).le))
    exact (div_le_iff₀ (exp_pos _)).mpr (by rw [mul_comm]; exact hu')
  obtain ⟨hgi,hr⟩ := radial hb hz hm hn hi htan (hu.div_const _) (fun x =>
    div_nonneg (hU x) (exp_pos _).le) hw'
  have hui : Integrable U m := by
    have e : U = fun x => g x * exp (1/2) := by
      funext x
      exact (div_mul_cancel₀ _ (exp_pos _).ne').symm
    rw [e]
    exact hgi.mul_const _
  refine ⟨hui,hz.trans_le (integral_mono (hi 0 le_rfl) hui hl),?_⟩
  have hi' := (div_lt_iff₀ hz).mp (hr.trans_lt (Mass.shell_lt_two hb hb'))
  rw [integral_div, div_lt_iff₀ (exp_pos _)] at hi'
  rw [show √(exp 1) = exp (1/2) by
    rw [sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le, sq, ← exp_add]
    norm_num]
  linarith only [hi']

/-- From the first variation at zero to the mass ratio, with the first block
loss of 1/2. A x t is the expanded density and U is the full proposal density.
The witness c is the scaled proximal displacement; no radial integral is assumed. -/
theorem proposal {A : E → ℝ → ℝ} {U : E → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hm : Measurable (uncurry A))
    (hn : ∀ x t, 0 ≤ t → 0 ≤ A x t)
    (hi : ∀ t, 0 ≤ t → Integrable (fun x => A x t) m)
    (hmono : ∀ x, MonotoneOn (A x) (Ici 0))
    (hz : 0 < ∫ x, A x 0 ∂m)
    (hc : ConcaveOn ℝ (Ici 0) (fun t => log (∫ x, A x t ∂m)))
    (hd : HasDerivWithinAt (fun t => log (∫ x, A x t ∂m)) b (Ioi 0) 0)
    (hu : Measurable U) (hl : ∀ x, A x 0 ≤ U x)
    (hw : ∀ x, ∃ c : ℝ, 0 ≤ c ∧ U x ≤ exp (1/2) * (gauss c * A x c)) :
    Integrable U m ∧ 0 < (∫ x, U x ∂m) ∧
      (∫ x, U x ∂m) ≤ 2*√(exp 1) * (∫ x, A x 0 ∂m) := by
  let φ := fun t => ∫ x, A x t ∂m
  have hφ (t : ℝ) (ht : 0 ≤ t) : 0 < φ t :=
    hz.trans_le (integral_mono (hi 0 le_rfl) (hi t ht)
      fun x => hmono x (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
  have htan (t : ℝ) (ht : 0 ≤ t) := Mass.horizontal hφ hc hd ht
  exact of_growth hb hb' hm hn hi hmono hz htan hu hl hw

end BPS.Shell
