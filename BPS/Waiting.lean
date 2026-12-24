module

public import BPS.Race
public import Mathlib.Probability.Distributions.Exponential

/-! Recover the law on a bounded interval from survival, including the
case of a candidate clock which does not ring at all. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace BPS.Race

variable {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ} {a f : ℝ → ℝ}

structure Waiting (P : Measure ℝ) (h : ℝ) (a f : ℝ → ℝ) : Prop where
  horizon : 0 ≤ h
  start : a 0 = 1
  density : Continuous f
  nonneg : ∀ t, 0 ≤ t → 0 ≤ f t
  deriv : ∀ t, HasDerivAt a (-(f t)) t
  tail : ∀ t ∈ Icc 0 h, P.real (Ioi t) = a t

theorem Waiting.restrict (w : Waiting P h a f) :
    P.restrict (Ioc 0 h) =
      (volume.restrict (Ioc 0 h)).withDensity (fun t => ENNReal.ofReal (f t)) := by
  apply Measure.ext_of_Iic
  intro u
  have he : Iic u ∩ Ioc 0 h = Ioc 0 (min u h) := by
    ext x
    simp [and_left_comm]
  rw [Measure.restrict_apply measurableSet_Iic,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,he]
  let t := min u h
  by_cases ht : 0 ≤ t
  · have hi : IntegrableOn f (Icc 0 t) := w.density.integrableOn_Icc
    have hj : IntegrableOn f (Ioc 0 t) := hi.mono_set Ioc_subset_Icc_self
    have hc : P.real (Ioc 0 t) = 1 - a t := by
      rw [← Ioi_sdiff_Ioi,measureReal_sdiff (Ioi_subset_Ioi ht) measurableSet_Ioi,
        w.tail _ ⟨le_rfl,w.horizon⟩,w.start,w.tail _ ⟨ht,min_le_right _ _⟩]
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0:ℝ)) (b := t) (fun x _ => w.deriv x) (w.density.neg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_of_le ht,w.start] at hh
    have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact w.nonneg x hx.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hj hn,
      show (∫ x in Ioc 0 t, f x) = P.real (Ioc 0 t) by linarith only [hc,hh],
      measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · simp [Ioc_eq_empty_of_le (le_of_not_ge ht : min u h ≤ 0)]

theorem Waiting.positive (w : Waiting P h a f) : ∀ᵐ t ∂P, 0 < t := by
  apply (mem_ae_iff_prob_eq_one measurableSet_Ioi).mpr
  have he := (w.tail 0 ⟨le_rfl,w.horizon⟩).trans w.start
  rw [measureReal_def] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    (by simpa using he)

theorem Waiting.atom (w : Waiting P h a f) {t : ℝ} (ht : t ∈ Icc 0 h) :
    P {t} = 0 := by
  rcases ht.1.eq_or_lt with he|he
  · subst t
    exact measure_mono_null (show {(0:ℝ)} ⊆ {x | ¬0 < x} by simp) (ae_iff.mp w.positive)
  have he' : P.restrict (Ioc 0 h) {t} = 0 := by
    rw [w.restrict,withDensity_apply _ (measurableSet_singleton _)]
    simp
  rwa [Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_left.mpr (singleton_subset_iff.mpr (show t ∈ Ioc 0 h from ⟨he,ht.2⟩))] at he'

theorem Waiting.closed (w : Waiting P h a f) {t : ℝ} (ht : t ∈ Icc 0 h) :
    P (Ici t) = ENNReal.ofReal (a t) := by
  rw [← w.tail _ ht,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    show Ici t = Ioi t ∪ {t} by ext; simp [le_iff_eq_or_lt],
    measure_union (by simp) (measurableSet_singleton _),w.atom ht,add_zero]

theorem exp_tail {γ t : ℝ} (hg : 0 < γ) (ht : 0 ≤ t) :
    (expMeasure γ).real (Ioi t) = exp (-(γ*t)) := by
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hg
  rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,← cdf_eq_real,
    cdf_expMeasure_eq hg]
  simp [ht]

theorem refresh {γ : ℝ} (hg : 0 < γ) (hh : 0 ≤ h) :
    Waiting (expMeasure γ) h (fun u => exp (-(γ*u))) (fun u => γ*exp (-(γ*u))) := by
  refine ⟨hh,by simp,by fun_prop,fun _ _ => by positivity,?_,fun _ ht => exp_tail hg ht.1⟩
  intro t
  convert (hasDerivAt_neg_exp_mul_exp (r := γ) (x := t)).neg using 1
  ext
  simp

/-- A sentinel strictly beyond h represents an infinite waiting time. -/
@[expose] noncomputable def proposed (s B h z : ℝ) :=
  if 0 < B then Clock.time s B z else h+1

theorem proposal_meas : Measurable (fun p : ℝ × ℝ × ℝ × ℝ =>
    proposed p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold proposed Clock.time
  apply Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst)
  · apply Measurable.ite (measurableSet_le measurable_const measurable_fst) <;> fun_prop
  · fun_prop

theorem candidate (s B : ℝ) (hb : 0 < B ∨ (s = 0 ∧ B = 0)) (hh : 0 ≤ h) :
    Waiting ((expMeasure 1).map (proposed s B h)) h
      (fun t => exp (-Clock.hazard s B t))
      (fun t => upper s B t * exp (-Clock.hazard s B t)) := by
  have hu : Continuous (upper s B) := by unfold upper; fun_prop
  have hz : alive s B 0 = fun t => exp (-Clock.hazard s B t) := by ext; simp [alive]
  have hc : Continuous (fun t => exp (-Clock.hazard s B t)) := hz ▸ continuous s B 0
  refine ⟨hh,by simp [Clock.hazard],hu.mul hc,
    fun _ _ => mul_nonneg (le_max_right _ _) (exp_pos _).le,?_,?_⟩
  · intro t
    simpa [hz] using derivative s B 0 t
  intro t ht
  have hm : Measurable (proposed s B h) :=
    proposal_meas.comp (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  rw [map_measureReal_apply hm measurableSet_Ioi]
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  change (expMeasure 1).real {z | t < proposed s B h z} = _
  rcases hb with hb|⟨rfl,rfl⟩
  · simp only [proposed,hb,↓reduceIte]
    apply Clock.survival hb s (E := id) (refresh one_pos hh).positive _ ht.1
    intro z hz
    simpa [Ioi] using exp_tail one_pos hz
  simp [proposed,Clock.hazard,show t < h+1 by linarith [ht.2]]

end BPS.Race
