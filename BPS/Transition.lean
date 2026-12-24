module

public import BPS.Moments
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! L² regularity under a stationary transition by conditioning the density. -/

public section
open MeasureTheory
namespace BPS.Moments

variable {X : Type*} [MeasurableSpace X] {μ ρ τ : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]

/-- The input to the transition consists of a stationary pair and its
reweighting on the starting coordinate. There is no L² assumption on τ. -/
theorem regular {K : Measure (X × X)} (hfst : K.map Prod.fst = μ) (hsnd : K.map Prod.snd = μ)
    (ht : (K.withDensity (fun z => ρ.rnDeriv μ z.1)).map Prod.snd = τ)
    (ha : ρ ≪ μ) (hi : Integrable (fun x => (ρ.rnDeriv μ x).toReal) ρ) :
    τ ≪ μ ∧ Integrable (fun x => (τ.rnDeriv μ x).toReal) τ ∧
    ∀ f : X → ℝ, Measurable f → Integrable f τ →
      (∫ z, (ρ.rnDeriv μ z.1).toReal * f z.2 ∂K) = ∫ x, f x ∂τ := by
  let r := fun z : X × X => ρ.rnDeriv μ z.1
  let L := K.withDensity r
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).comp measurable_fst
  have : IsProbabilityMeasure K := (Measure.isProbabilityMeasure_map_iff
    measurable_fst.aemeasurable).mp (by rw [hfst]; infer_instance)
  change L.map Prod.snd = τ at ht
  have : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff
    measurable_snd.aemeasurable).mp (by rw [ht]; infer_instance)
  have hl : L ≪ K := withDensity_absolutelyContinuous _ _
  have hτ := hl.map measurable_snd
  rw [ht,hsnd] at hτ
  refine ⟨hτ,?_,?_⟩
  · have h2 : MemLp (fun z => (L.rnDeriv K z).toReal) 2 K := by
      have hbase : MemLp (fun x => (ρ.rnDeriv μ x).toReal) 2 (K.map Prod.fst) := by
        rw [hfst,memLp_two_iff_integrable_sq (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable]
        simp only [sq]
        exact (integrable_toReal_rnDeriv_mul_iff ha).mpr hi
      apply (hbase.comp_of_map measurable_fst.aemeasurable).ae_eq
      filter_upwards [Measure.rnDeriv_withDensity K hr] with z hz
      exact congrArg ENNReal.toReal hz.symm
    have he := toReal_rnDeriv_map hl measurable_snd
    rw [ht,hsnd] at he
    have hp : MemLp (fun z : X × X => (τ.rnDeriv μ z.2).toReal) 2 K :=
      (h2.condExp (by norm_num : (1:ENNReal) ≤ 2)).ae_eq he.symm
    have hu : MemLp (fun x => (τ.rnDeriv μ x).toReal) 2 (K.map Prod.snd) :=
      (memLp_map_measure_iff (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable measurable_snd.aemeasurable).mpr hp
    rw [hsnd,memLp_two_iff_integrable_sq (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable] at hu
    simp only [sq] at hu
    exact (integrable_toReal_rnDeriv_mul_iff hτ).mp hu
  · intro f hf _
    have hn : ∀ᵐ z ∂K, r z < ⊤ := by
      apply ae_of_ae_map (μ := K) (p := fun x => ρ.rnDeriv μ x < ⊤) measurable_fst.aemeasurable
      rw [hfst]
      exact Measure.rnDeriv_lt_top _ _
    rw [← ht,integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    exact (integral_withDensity_eq_integral_toReal_smul hr hn (fun z => f z.2)).symm

end BPS.Moments
