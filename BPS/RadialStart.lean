module

public import BPS.Radial
public import BPS.TapeRate
public import Mathlib.MeasureTheory.Integral.Layercake

/-! Median conditioning and the distribution-function test in F.2. -/
@[expose] public section
open Real MeasureTheory Set
open scoped ENNReal
namespace BPS.Radial

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : Ω → ℝ} {m : ℝ}

noncomputable def start (μ : Measure Ω) (R : Ω → ℝ) (m : ℝ) :=
  (2:ℝ≥0∞) • μ.restrict {x | R x ≤ m}

theorem median_start (hr : Measurable R) (hm : μ.real {x | R x ≤ m} = 1/2) :
    let ν := start μ R m
    IsProbabilityMeasure ν ∧ ν ≪ μ ∧
    Integrable (fun x => (ν.rnDeriv μ x).toReal) ν ∧
    (∫ x, (ν.rnDeriv μ x).toReal ∂ν) - 1 = 1 ∧
    ∀ u, ν.real {x | R x ≤ u} = min (2*μ.real {x | R x ≤ u}) 1 := by
  let A := fun u => {x | R x ≤ u}
  have ha (u) : MeasurableSet (A u) := measurableSet_le hr measurable_const
  let ν := start μ R m
  have hp : IsProbabilityMeasure ν := by
    constructor
    change ((2:ℝ≥0∞) • μ.restrict (A m)) univ = _
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,← ofReal_measureReal
      (measure_ne_top μ (A m)),show μ.real (A m) = 1/2 from hm]
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  let f := (A m).indicator (fun _ => (2:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator (ha m)
  have hν : μ.withDensity f = ν := by
    rw [show f = (A m).indicator (fun _ => (2:ℝ≥0∞)) from rfl,
      withDensity_indicator (ha m),withDensity_const]
    rfl
  have hac : ν ≪ μ := hν ▸ withDensity_absolutelyContinuous μ f
  have hs : ∀ᵐ x ∂ν, x ∈ A m := by
    rw [ae_iff]
    change ((2:ℝ≥0∞) • μ.restrict (A m)) (A m)ᶜ = 0
    simp [Measure.restrict_apply (ha m).compl]
  have he : (fun x => (ν.rnDeriv μ x).toReal) =ᵐ[ν] fun _ => (2:ℝ) := by
    have hx := Measure.rnDeriv_withDensity μ hf
    rw [hν] at hx
    filter_upwards [hac.ae_le hx,hs] with x hx' hs'
    simp [hx',f,hs']
  refine ⟨hp,hac,(integrable_const _).congr he.symm,?_,?_⟩
  · change (∫ x, (ν.rnDeriv μ x).toReal ∂ν) - 1 = 1
    rw [integral_congr_ae he]
    norm_num
  intro u
  change ((2:ℝ≥0∞) • μ.restrict (A m)).real (A u) = min (2*μ.real (A u)) 1
  rw [measureReal_def,smul_apply,smul_eq_mul,Measure.restrict_apply (ha u),
    ENNReal.toReal_mul,ENNReal.toReal_ofNat,← measureReal_def]
  change μ.real (A m) = _ at hm
  rcases le_total u m with hu|hu
  · have ha' : A u ⊆ A m := fun _ hx => le_trans hx hu
    rw [inter_eq_left.mpr ha',min_eq_left (by linarith [measureReal_mono (μ := μ) ha'])]
  have ha' : A m ⊆ A u := fun _ hx => le_trans hx hu
  rw [inter_eq_right.mpr ha',min_eq_right (by linarith [measureReal_mono (μ := μ) ha']),hm]
  norm_num

noncomputable def weight (ε u : ℝ) := max (min u (1-u)-ε) 0

theorem weight_mass {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1/2) :
    (∫ u in (0:ℝ)..1, weight ε u ^ 2) = (1-2*ε)^3/12 := by
  let f := fun u => weight ε u ^ 2
  have hc : Continuous f := by unfold f weight; fun_prop
  have hr : (∫ u in (1/2:ℝ)..1, f u) = ∫ u in (0:ℝ)..1/2, f u := by
    have eq : (fun u => f (1-u)) = f := by
      funext u
      simp [f,weight,min_comm]
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1/2) f 1
    rw [eq,sub_zero,show (1:ℝ)-1/2=1/2 by norm_num] at h
    exact h.symm
  have hl : (∫ u in (0:ℝ)..ε, f u) = 0 := by
    rw [intervalIntegral.integral_of_le he]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have h := sub_nonpos.mpr ((min_le_left t (1-t)).trans ht.2)
    simp [f,weight,max_eq_right h]
  have hm : (∫ u in ε..1/2, f u) = (1/2-ε)^3/3 := by
    have eq : (∫ u in ε..1/2, f u) = ∫ u in ε..1/2, (u-ε)^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le he'.le]
      intro u hu
      simp [f,weight,min_eq_left (show u ≤ 1-u by linarith [hu.2]),
        max_eq_left (sub_nonneg.mpr hu.1)]
    rw [eq,intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^2) ε,integral_pow]
    norm_num
  change (∫ u in (0:ℝ)..1, f u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) 1),hr,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε (1/2)),hl,hm]
  ring


theorem abs_moment {S : Ω → ℝ} {k : ℝ} (hk : 0 < k) (hm : Measurable S)
    (hi : Integrable S μ)
    (hs : ∀ u : ℝ, 0 ≤ u → μ.real {x | |S x| ≤ u} ≤ 4*k*u) :
    1/(8*k) ≤ ∫ x, |S x| ∂μ := by
  let b := 1/(4*k)
  have hb : 0 < b := by unfold b; positivity
  have h₁ : (∫ u in Ioc 0 b, 1-4*k*u) = 1/(8*k) := by
    rw [← intervalIntegral.integral_of_le hb.le,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun t : ℝ => 4*k*t) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
    simp only [sub_zero,smul_eq_mul,mul_one,zero_pow (by decide : 2 ≠ 0)]
    unfold b
    field_simp
    ring
  have hx : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] (fun u => 1-4*k*u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have he := (le_div_iff₀ (by positivity : 0 < 4*k)).mp hu.2
    change 0 ≤ 1-4*k*u
    linarith
  rw [← h₁,← ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun x => abs_nonneg (S x)),ofReal_integral_eq_lintegral_ofReal
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self) hx,
    ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _),
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun _ => abs_nonneg _) hi.abs.aemeasurable]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono
    (show Ioc 0 b ⊆ Ioi 0 from fun _ ht => ht.1) le_rfl) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [show {x | u < |S x|} = {x | |S x| ≤ u}ᶜ by ext; simp,
    ← ofReal_measureReal (measure_ne_top _ _),
    probReal_compl_eq_one_sub (measurableSet_le (show Measurable (fun x => |S x|) by fun_prop) measurable_const)]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hs u hu.1.le) _)

theorem chi_peak {d r : ℝ} (hd : 2 ≤ d) (hr : 0 < r) :
    r^(d-3/2) * exp (-r) ≤ (d-3/2)^(d-3/2) * exp (-(d-3/2)) := by
  let a := d-3/2
  have ha : 0 < a := by unfold a; linarith
  have hl := log_le_sub_one_of_pos (show 0 < r/a by positivity)
  rw [log_div hr.ne' ha.ne'] at hl
  have hh := mul_le_mul_of_nonneg_right hl ha.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ ha.ne'] at hh
  change r^a * exp (-r) ≤ a^a * exp (-a)
  rw [rpow_def_of_pos hr,rpow_def_of_pos ha,← exp_add,← exp_add,exp_le_exp]
  linarith

theorem radius_increases {ν : Measure Ω} [IsProbabilityMeasure ν]
    (hr : Measurable R) (hm : μ.real {x | R x ≤ m} = 1/2)
    (hn : ∀ x, 0 ≤ R x) (hi : Integrable R (start μ R m)) (hj : Integrable R ν)
    (dom : ∀ A, MeasurableSet A → ν.real A ≤ 2*μ.real A) :
    (∫ x, R x ∂start μ R m) ≤ ∫ x, R x ∂ν := by
  obtain ⟨hp,_,_,_,hc⟩ := median_start hr hm
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hn),
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hn) hr.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hn) hr.aemeasurable]
  apply lintegral_mono
  intro u
  have hs : MeasurableSet {x | R x ≤ u} := measurableSet_le hr measurable_const
  change (start μ R m) {x | u < R x} ≤ ν {x | u < R x}
  rw [show {x | u < R x} = {x | R x ≤ u}ᶜ by ext; simp,
    ← ofReal_measureReal (measure_ne_top (start μ R m) _),
    ← ofReal_measureReal (measure_ne_top ν _),
    probReal_compl_eq_one_sub hs,probReal_compl_eq_one_sub hs,hc]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (le_min (dom _ hs) ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)) _)

end BPS.Radial
