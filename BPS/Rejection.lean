module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Terminal rejection on a measurable space. Total variation uses the event convention. -/

public section

open MeasureTheory Set
namespace BPS.Rejection

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

@[expose] def TVle (μ ν : Measure Ω) (δ : ℝ) : Prop :=
  ∀ A : Set Ω, MeasurableSet A → |μ.real A - ν.real A| ≤ δ

theorem integrable01 {p : Ω → ℝ} (hp : Measurable p)
    (hb : ∀ x, p x ∈ Icc (0 : ℝ) 1) : Integrable p μ :=
  (integrable_const (μ := μ) (1 : ℝ)).mono' hp.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb x).1] using (hb x).2)

/-- The event definition of TV controls every measurable test valued in [0,1]. -/
theorem test {δ : ℝ} (ht : TVle μ ν δ) {p : Ω → ℝ}
    (hp : Measurable p) (hb : ∀ x, p x ∈ Icc (0 : ℝ) 1) :
    |(∫ x, p x ∂μ) - ∫ x, p x ∂ν| ≤ δ := by
  let f (ρ : Measure Ω) (t : ℝ) := ρ.real {x | t < p x}
  have rep (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      (∫ x, p x ∂ρ) = ∫ t in Ioc (0:ℝ) 1, f ρ t := by
    rw [(integrable01 hp hb).integral_eq_integral_meas_lt (ae_of_all _ fun x => (hb x).1)]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro t ht'
    have ht1 : 1 ≤ t := le_of_not_ge fun h => ht'.2 ⟨ht'.1, h⟩
    have hset : {x | t < p x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx => (not_lt_of_ge ((hb x).2.trans ht1)) hx
    simp [hset]
  have ints (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      IntegrableOn (f ρ) (Ioc (0:ℝ) 1) := by
    have hm : Antitone (f ρ) := fun _ _ h => measureReal_mono
      (fun _ hx => lt_of_le_of_lt h hx)
    apply (integrableOn_const (C := (1:ℝ)) (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤)).mono'
      hm.measurable.aestronglyMeasurable
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg)]
      exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  rw [rep μ, rep ν, ← integral_sub (ints μ) (ints ν), ← Real.norm_eq_abs]
  have b := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0:ℝ) 1)
    (f := fun t => f μ t - f ν t) (C := δ) (by simp)
    (fun t _ => by rw [Real.norm_eq_abs]; exact ht _ (measurableSet_lt measurable_const hp))
  simpa [Measure.real] using b

/-- Geometric cost series for independent restarts, given the cost of a reached trial. -/
theorem restart {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (c : ℝ) :
    HasSum (fun n : ℕ => (1-b)^n * c) (c/b) := by
  simpa [div_eq_mul_inv, mul_comm] using
    (hasSum_geometric_of_lt_one (sub_nonneg.mpr hb') (by linarith : 1-b < 1)).mul_right c

theorem ratio {a b x y δ C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 1 ≤ C*a) (hy : 0 ≤ y) (hyb : y ≤ b)
    (h1 : |x-y| ≤ δ) (h2 : |(a-x)-(b-y)| ≤ δ) :
    |x/a-y/b| ≤ C*δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  have hm : δ ≤ a*(C*δ) := by nlinarith [mul_le_mul_of_nonneg_right hc hδ]
  have u : 0 ≤ y/b := by positivity
  have v : 0 ≤ 1-y/b := sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by simpa))
  have e : a*(x/a-y/b) = (1-y/b)*(x-y) - (y/b)*((a-x)-(b-y)) := by
    field_simp
    ring
  apply le_of_mul_le_mul_left _ ha
  rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, e, abs_le]
  obtain ⟨l,r⟩ := abs_le.mp h1
  obtain ⟨s,t⟩ := abs_le.mp h2
  constructor
  · linarith only [hm, mul_le_mul_of_nonneg_left l v, mul_le_mul_of_nonneg_left t u]
  · linarith only [hm, mul_le_mul_of_nonneg_left r v, mul_le_mul_of_nonneg_left s u]

/-- A.3. The two ratios are the conditional laws of the accepted event.
The reciprocal bound gives the mean attempt bound under independent restarts. -/
theorem accepted {δ C : ℝ} (hc : 0 < C) (hδ : δ ≤ 1/(2*C))
    (ht : TVle μ ν δ) {p : Ω → ℝ} (hp : Measurable p)
    (hb : ∀ x, p x ∈ Icc (0 : ℝ) 1) (ha : 1/C ≤ ∫ x, p x ∂μ) :
    0 < (∫ x, p x ∂ν) ∧ 1/(∫ x, p x ∂ν) ≤ 2*C ∧
    ∀ A : Set Ω, MeasurableSet A →
      |(∫ x in A, p x ∂μ)/(∫ x, p x ∂μ) -
       (∫ x in A, p x ∂ν)/(∫ x, p x ∂ν)| ≤ C*δ := by
  have h : 1/(2*C) ≤ ∫ x, p x ∂ν := by
    have he : 1/C = 2*(1/(2*C)) := by field_simp
    linarith [(abs_le.mp (test ht hp hb)).2]
  have hn := lt_of_lt_of_le (by positivity : 0 < 1/(2*C)) h
  refine ⟨hn, (div_le_iff₀ hn).mpr ?_, fun A hA => ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 2*C)] at h
    linarith
  have hint := integrable01 (μ := ν) hp hb
  have bound (B : Set Ω) (hB : MeasurableSet B) :
      |(∫ x in B, p x ∂μ) - ∫ x in B, p x ∂ν| ≤ δ := by
    rw [← integral_indicator hB, ← integral_indicator hB]
    apply test ht (hp.indicator hB)
    intro x
    by_cases hx : x ∈ B
    · simpa [hx] using hb x
    · simp [hx]
  have hpos (B : Set Ω) : 0 ≤ ∫ x in B, p x ∂ν :=
    integral_nonneg fun x => (hb x).1
  have hsum := integral_add_compl hA hint
  refine ratio (lt_of_lt_of_le (by positivity) ha) hn ?_ (hpos A)
    (by linarith [hpos Aᶜ]) (bound A hA) ?_
  · rw [div_le_iff₀ hc] at ha
    linarith
  · rw [← integral_add_compl hA (integrable01 (μ := μ) hp hb), ← hsum,
      add_sub_cancel_left, add_sub_cancel_left]
    exact bound _ hA.compl

end BPS.Rejection
