module

public import BPS.NullHistory
public import BPS.OrthantScale
public import Mathlib.MeasureTheory.Integral.Layercake

/-! A second proof of the rejection estimate conditional on a genuine
flight. It uses just a survival inequality, with no intensity identity or
smoothness hypothesis for the proposed rate. -/
@[expose] public section
open Real MeasureTheory Set
open scoped ENNReal
namespace BPS.GeneralRate

theorem trunc_gaussian {σ h : ℝ} (hs : 0 ≤ σ) (hh : 0 ≤ h) :
    1 - exp (-(σ*h^2/2)) ≤ √(2*σ/π) * ∫ t in Ioo 0 h, Orthant.bell σ t := by
  rcases hs.eq_or_lt with he|hp
  · simp [← he]
  let f := Orthant.bell σ
  have hi := Orthant.bell_integrable hp
  have hz : √(2*σ/π) * Orthant.Z σ = 1 := by
    rw [Orthant.Z,← sqrt_mul (by positivity),show 2*σ/π*(π/(2*σ))=1 by field_simp,sqrt_one]
  have ha : (∫ t in Ioi h, f t) ≤ exp (-(σ*h^2/2)) * Orthant.Z σ := by
    rw [← Orthant.bell_half hp,← integral_const_mul]
    have he : (∫ t in Ioi h, f t) = ∫ t in Ioi 0, f (t+h) := by
      rw [← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self ((Ioi h).indicator f) h,← integral_indicator measurableSet_Ioi]
      simp [indicator]
    rw [he]
    apply setIntegral_mono_on (hi.comp_add_right h).integrableOn
      (hi.const_mul _).integrableOn measurableSet_Ioi
    intro t ht
    unfold Orthant.bell
    rw [← exp_add,exp_le_exp]
    linarith only [mul_nonneg (mul_nonneg hs hh) (show 0 ≤ t from ht.le)]
  have he := intervalIntegral.integral_Ioi_sub_Ioi' (hi.integrableOn (s := Ioi (0:ℝ)))
    (hi.integrableOn (s := Ioi h))
  rw [intervalIntegral.integral_of_le hh,Orthant.bell_half hp] at he
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← he,mul_sub,hz]
  unfold f at ha
  linarith only [mul_le_mul_of_nonneg_left ha (sqrt_nonneg (2*σ/π)),
    congrArg (fun z => exp (-(σ*h^2/2))*z) hz]

variable {K : ℝ → Measure ℝ} {δ : ℝ → ℝ → ℝ} {σ T : ℝ}

/-- On a genuine flight of length h, the probability of another rejected
proposal is at most c times the expected time spent up to that proposal
or the end of the flight. -/
theorem Excess.charge (p : Excess K δ σ T) (hs : 0 ≤ σ)
    {h : ℝ} (hh : h ∈ Icc 0 T) :
    K h (Ioo 0 h) ≤ ENNReal.ofReal (√(2*σ/π)) *
      ∫⁻ z, ENNReal.ofReal (min h (max z 0)) ∂K h := by
  have := p.prob h hh
  have hu : (K h).real (Ioo 0 h) ≤ 1 - exp (-(σ*h^2/2)) := by
    refine (measureReal_mono (show Ioo 0 h ⊆ (Ioi h)ᶜ from fun _ hu => not_lt_of_ge hu.2.le)).trans ?_
    rw [probReal_compl_eq_one_sub measurableSet_Ioi]
    exact sub_le_sub_left (p.floor hh ⟨hh.1,le_rfl⟩) _
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine (ENNReal.ofReal_le_ofReal (hu.trans (trunc_gaussian hs hh.1))).trans ?_
  have hi : IntegrableOn (Orthant.bell σ) (Ioo 0 h) volume :=
    (Continuous.integrableOn_Icc (by unfold Orthant.bell; fun_prop)).mono_set Ioo_subset_Icc_self
  rw [ENNReal.ofReal_mul (sqrt_nonneg _),ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => (exp_pos _).le),
    lintegral_eq_lintegral_meas_lt (K h) (f := fun z => min h (max z 0))
      (ae_of_all _ fun _ => le_min hh.1 (le_max_right _ _)) (by fun_prop)]
  apply mul_le_mul_right
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono (show Ioo 0 h ⊆ Ioi 0 from fun _ ht => ht.1) le_rfl) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine le_trans (ENNReal.ofReal_le_ofReal (p.floor hh ⟨ht.1.le,ht.2.le⟩)) ?_
  rw [ofReal_measureReal (measure_ne_top _ _)]
  exact measure_mono fun z hz => lt_min ht.2 (lt_of_lt_of_le hz (le_max_left _ _))

/-- Truncated first moment of the number of insertions, using the fresh
waiting law at the new anchor after every rejection. -/
noncomputable def inserted (K : ℝ → Measure ℝ) : ℕ → ℝ → ℝ≥0∞
  | 0, _ => 0
  | n+1, h => K h (Ioo 0 h) + ∫⁻ z in Ioo 0 h, inserted K n (h-z) ∂K h

theorem Excess.inserted_le (p : Excess K δ σ T) (hs : 0 ≤ σ)
    {h : ℝ} (hh : h ∈ Icc 0 T) :
    (⨆ n, inserted K n h) ≤ ENNReal.ofReal (√(2*σ/π)) * ENNReal.ofReal h := by
  apply iSup_le
  intro n
  induction n generalizing h with
  | zero => simp [inserted]
  | succ n ih =>
    have := p.prob h hh
    let c := ENNReal.ofReal (√(2*σ/π))
    have h₁ : (∫⁻ z in Ioo 0 h, inserted K n (h-z) ∂K h) ≤
        ∫⁻ z, c * ENNReal.ofReal (h-min h (max z 0)) ∂K h := by
      refine le_trans ?_ (setLIntegral_le_lintegral (Ioo 0 h) _)
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [max_eq_left hz.1.le,min_eq_right hz.2.le]
      exact ih ⟨sub_nonneg.mpr hz.2.le,(sub_le_self h hz.1.le).trans hh.2⟩
    rw [inserted]
    refine (add_le_add (p.charge hs hh) h₁).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (by fun_prop)]
    refine le_trans ?_ (show (∫⁻ _z, c * ENNReal.ofReal h ∂K h) ≤ c * ENNReal.ofReal h by simp)
    apply lintegral_mono
    intro z
    change c * _ + c * _ ≤ _
    rw [← mul_add,← ENNReal.ofReal_add (le_min hh.1 (le_max_right _ _))
      (sub_nonneg.mpr (min_le_left _ _)),add_sub_cancel]

end BPS.GeneralRate
