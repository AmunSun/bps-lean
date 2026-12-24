module

public import BPS.PerimeterCone
public import BPS.PerimeterJoin

/-! A finite measure for the wall charge, including nonsmooth wall points. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Perimeter Filter
open scoped Topology

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace D] [FiniteDimensional ℝ E] in
theorem rough_cone (hi : (interior b.S).Nonempty)
    {x : E} (hx : x ∈ frontier (closure b.S)) :
    ∃ L : ℝ, 1 < L ∧ Cone b.S L x := by
  obtain ⟨c,hc⟩ := hi
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  have hn : x ≠ c := by
    rintro rfl
    exact hx.2 (interior_mono subset_closure hc)
  have hd : 0 < ‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let s := min r ‖x-c‖/2
  have hs : 0 < s := by unfold s; positivity
  have hl : s < ‖x-c‖ := (half_lt_self (lt_min hr hd)).trans_le (min_le_right _ _)
  refine ⟨‖x-c‖/s,(one_lt_div hs).mpr hl,‖x-c‖⁻¹ • (x-c),s,?_,hs,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_cancel₀ hd.ne']
  intro z hz
  rw [← mul_smul,mul_div_cancel₀ _ hs.ne',smul_inv_smul₀ hd.ne',sub_sub_cancel] at hz
  exact hr' (Metric.mem_ball.mpr (by
    rw [dist_eq_norm]
    exact hz.trans_lt ((half_lt_self (lt_min hr hd)).trans_le (min_le_left _ _))))

@[expose] noncomputable def wallMeasure :=
  ((surface E).restrict (frontier (closure b.S))).withDensity (fun x => ENNReal.ofReal (b.A x 0))

omit [CompleteSpace D] [FiniteDimensional ℝ E] in
theorem wall_finite
    (h : IntegrableOn (fun x => b.A x 0) (frontier (closure b.S)) (surface E)) :
    IsFiniteMeasure b.wallMeasure := by
  constructor
  rw [wallMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x => b.nonneg x 0 le_rfl)]
  exact ENNReal.ofReal_lt_top

omit [CompleteSpace D] [FiniteDimensional ℝ E] in
theorem wall_real
    (h : IntegrableOn (fun x => b.A x 0) (frontier (closure b.S)) (surface E)) :
    b.wallMeasure.real univ = b.wall (surface E) ∧
    ∀ K : Set E, IsCompact K → K ⊆ frontier (closure b.S) →
      b.wallMeasure.real K = ∫ x in K, b.A x 0 ∂surface E := by
  have he (S : Set E) (hS : IntegrableOn (fun x => b.A x 0) S (surface E)) :=
    ofReal_integral_eq_lintegral_ofReal hS (ae_of_all _ fun x => b.nonneg x 0 le_rfl)
  constructor
  · rw [measureReal_def,wallMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← he _ h,ENNReal.toReal_ofReal (integral_nonneg fun x => b.nonneg x 0 le_rfl)]
    rfl
  intro K hk hs
  rw [measureReal_def,wallMeasure,withDensity_apply _ hk.measurableSet,
    Measure.restrict_restrict hk.measurableSet,inter_eq_self_of_subset_left hs,← he _ (h.mono_set hs),
    ENNReal.toReal_ofReal (integral_nonneg fun x => b.nonneg x 0 le_rfl)]

end BPS.Blocks
