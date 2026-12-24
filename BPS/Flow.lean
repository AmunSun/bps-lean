module

public import BPS.Invariant
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Transporting a centered density in L² along a measure-preserving readout. -/

public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Flow

abbrev Space {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ρ : Measure X} {ν : Measure Y} {F : X → Y}

@[expose] noncomputable def lift (h : MeasurePreserving F μ ν) :
    Space ν →ₗᵢ[ℝ] Space μ := Lp.compMeasurePreservingₗᵢ ℝ F h

@[expose] noncomputable def push (h : MeasurePreserving F μ ν) :
    Space μ →L[ℝ] Space ν := ContinuousLinearMap.adjoint (lift h).toContinuousLinearMap

theorem push_lift (h : MeasurePreserving F μ ν) (g : Space ν) :
    push h (lift h g) = g := by
  apply ext_inner_left ℝ
  intro y
  rw [push,ContinuousLinearMap.adjoint_inner_right]
  exact (lift h).inner_map_map y g

theorem contract (h : MeasurePreserving F μ ν) (g : Space μ) : ‖push h g‖ ≤ ‖g‖ := by
  have hn : ‖push h‖ ≤ 1 := by
    rw [push,ContinuousLinearMap.adjoint.norm_map]
    exact (lift h).norm_toContinuousLinearMap_le
  simpa using ((push h).le_of_opNorm_le hn g)

theorem square (g : Space μ) : ‖g‖^2 = ∫ x, (g x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem push_integral (h : MeasurePreserving F μ ν) (g : Space μ)
    {A : Set Y} (ha : MeasurableSet A) :
    (∫ y in A, push h g y ∂ν) = ∫ x in F ⁻¹' A, g x ∂μ := by
  let e := indicatorConstLp 2 ha (measure_ne_top ν A) (1:ℝ)
  have he : lift h e = indicatorConstLp 2 (h.measurable ha) (measure_ne_top μ _) (1:ℝ) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving e h,
      h.quasiMeasurePreserving.ae (indicatorConstLp_coeFn (p := 2) (hs := ha) (hμs := measure_ne_top ν A) (c := (1:ℝ))),
      indicatorConstLp_coeFn (p := 2) (hs := h.measurable ha) (hμs := measure_ne_top μ _) (c := (1:ℝ))]
      with x hx hy hz
    exact hx.trans (hy.trans hz.symm)
  rw [← L2.inner_indicatorConstLp_one ha (measure_ne_top ν _),push,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪lift h e,g⟫ = _
  rw [he,L2.inner_indicatorConstLp_one]

variable [IsProbabilityMeasure ρ]

theorem error_integral (ha : ρ ≪ μ) (s : Set X) :
    (∫ x in s, ((ρ.rnDeriv μ x).toReal - 1) ∂μ) = ρ.real s - μ.real s := by
  have hr : Integrable (fun x => (ρ.rnDeriv μ x).toReal) μ :=
    by simpa using (integrable_toReal_rnDeriv_mul_iff ha).mpr (integrable_const (1:ℝ))
  rw [integral_sub hr.integrableOn (integrable_const _),Measure.setIntegral_toReal_rnDeriv ha,
    setIntegral_const,smul_eq_mul,mul_one]

theorem push_error (h : MeasurePreserving F μ ν) (ha : ρ ≪ μ)
    {g : Space μ} (hg : ⇑g =ᵐ[μ] fun x => (ρ.rnDeriv μ x).toReal - 1) :
    ⇑(push h g) =ᵐ[ν] fun y => ((ρ.map F).rnDeriv ν y).toReal - 1 := by
  have : IsProbabilityMeasure (ρ.map F) :=
    (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  have ht := ha.map h.measurable
  rw [h.map_eq] at ht
  have hr : Integrable (fun y => ((ρ.map F).rnDeriv ν y).toReal) ν :=
    by simpa using (integrable_toReal_rnDeriv_mul_iff ht).mpr (integrable_const (1:ℝ))
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)) (hr.sub (integrable_const _)) ?_
  intro s hs _
  rw [push_integral h g hs,integral_congr_ae (ae_restrict_of_ae hg),
    error_integral ha,error_integral ht]
  simp only [measureReal_def,Measure.map_apply h.measurable hs,← h.map_eq]

theorem seed_mem (ha : ρ ≪ μ) (hi : Integrable (fun x => (ρ.rnDeriv μ x).toReal) ρ) :
    MemLp (Endpoint.error ρ μ) 2 μ :=
  (memLp_two_iff_integrable_sq
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.sub measurable_const).aestronglyMeasurable).mpr
    (Endpoint.square_integrable ha hi)

@[expose] noncomputable def seed (ha : ρ ≪ μ)
    (hi : Integrable (fun x => (ρ.rnDeriv μ x).toReal) ρ) : Space μ :=
  (seed_mem ha hi).toLp _

theorem seed_norm (ha : ρ ≪ μ) (hi : Integrable (fun x => (ρ.rnDeriv μ x).toReal) ρ) :
    ‖seed ha hi‖^2 = (∫ x, (ρ.rnDeriv μ x).toReal ∂ρ) - 1 := by
  have hs := (integrable_toReal_rnDeriv_mul_iff ha).mpr hi
  have hr : Integrable (fun x => (ρ.rnDeriv μ x).toReal) μ :=
    by simpa using (integrable_toReal_rnDeriv_mul_iff ha).mpr (integrable_const (1:ℝ))
  rw [square]
  refine Eq.trans (integral_congr_ae (show (fun x => (seed ha hi x)^2) =ᵐ[μ]
      fun x => (ρ.rnDeriv μ x).toReal * (ρ.rnDeriv μ x).toReal -
        2*(ρ.rnDeriv μ x).toReal + 1 from ?_)) ?_
  · filter_upwards [(seed_mem ha hi).coeFn_toLp] with x hx
    change seed ha hi x = _ at hx
    rw [hx,Endpoint.error]
    ring
  erw [integral_add (hs.sub (hr.const_mul 2)) (integrable_const _),
    integral_sub hs (hr.const_mul 2),integral_const_mul,integral_toReal_rnDeriv_mul ha,
    Measure.integral_toReal_rnDeriv ha,integral_const,probReal_univ,probReal_univ]
  simp
  ring

end BPS.Flow
