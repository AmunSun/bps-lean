module

public import BPS.Shell
public import BPS.Sampling

/-! Normalized laws and acceptance by a density ratio, including zero target density. -/

public section
open MeasureTheory Function Set Real

namespace BPS.Weighted

variable {E : Type*} [MeasurableSpace E] {m : Measure E} {f g : E → ℝ}

@[expose] noncomputable def law (m : Measure E) (f : E → ℝ) : Measure E :=
  m.withDensity (fun x => ENNReal.ofReal (f x / (∫ z, f z ∂m)))

theorem probability (hf : Integrable f m) (hn : ∀ x, 0 ≤ f x) (hz : 0 < ∫ z, f z ∂m) :
    IsProbabilityMeasure (law m f) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.div_const _)
      (ae_of_all _ fun x => div_nonneg (hn x) hz.le),
    integral_div, div_self hz.ne', ENNReal.ofReal_one]

theorem weighted_event (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hz : 0 < ∫ z, f z ∂m) {A : Set E} (hA : MeasurableSet A) (w : E → ℝ) :
    (∫ x in A, w x ∂law m f) = (∫ x in A, f x * w x ∂m) / (∫ z, f z ∂m) := by
  unfold law
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (hf.div_const _).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) w hA, ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp
  rw [ENNReal.toReal_ofReal (div_nonneg (hn x) hz.le), div_mul_eq_mul_div]

theorem ratio (h0 : ∀ x, 0 ≤ f x) (hdom : ∀ x, f x ≤ g x)
    (hf : Measurable f) (hg : Measurable g)
    (hz : 0 < ∫ z, f z ∂m) (hu : 0 < ∫ z, g z ∂m) :
    let p := fun x => f x / g x
    Measurable p ∧ (∀ x, p x ∈ Icc (0:ℝ) 1) ∧
    (∫ x, p x ∂law m g) = (∫ x, f x ∂m)/(∫ x, g x ∂m) ∧
    ∀ A : Set E, MeasurableSet A →
      (∫ x in A, p x ∂law m g) = (∫ x, p x ∂law m g) * (law m f).real A := by
  let p := fun x => f x / g x
  have hg0 (x) := (h0 x).trans (hdom x)
  have he : (fun x => g x * p x) = f := by
    funext x
    rcases (hg0 x).eq_or_lt with he|hp
    · simp [← he, (show f x = 0 by linarith [h0 x, hdom x])]
    · exact mul_div_cancel₀ _ hp.ne'
  have ht : (∫ x, p x ∂law m g) = (∫ x, f x ∂m)/(∫ x, g x ∂m) := by
    have h := weighted_event hg hg0 hu MeasurableSet.univ p
    rw [he, setIntegral_univ, setIntegral_univ] at h
    exact h
  refine ⟨hf.div hg, fun x => ⟨div_nonneg (h0 x) (hg0 x), ?_⟩, ht, ?_⟩
  · rcases (hg0 x).eq_or_lt with he|hp
    · simp [← he]
    · exact (div_le_iff₀ hp).mpr (by rw [one_mul]; exact hdom x)
  intro A hA
  have h := weighted_event hf h0 hz hA (fun _ => 1)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [ht, weighted_event hg hg0 hu hA p, he, h]
  field_simp

end BPS.Weighted
