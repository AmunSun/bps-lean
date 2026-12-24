module

public import BPS.PhaseCoreCenter

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The free motion preserves Lebesgue × Gaussian measure. The derivative
of any compact C¹ test along the flow can be paired against any L² vector. -/

public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace BPS.Blocks

open Flow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

@[expose] noncomputable def freeLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (Phase E) :=
  (volume : Measure E).prod (stdGaussian E)

instance freeLaw_loc : IsLocallyFiniteMeasure (freeLaw E) := by
  unfold freeLaw
  infer_instance

noncomputable abbrev FreeL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] := Space (freeLaw E)

@[expose] def FreeTest (n : WithTop ℕ∞) (g h : FreeL E) : Prop :=
  ∃ φ : Phase E → ℝ, ContDiff ℝ n φ ∧ HasCompactSupport φ ∧
    ⇑g =ᵐ[freeLaw E] φ ∧ ⇑h =ᵐ[freeLaw E] flightD φ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem free_fly_smooth (n : WithTop ℕ∞) (t : ℝ) : ContDiff ℝ n (fly (E := E) t) := by
  unfold fly
  fun_prop

theorem fly_measure (t : ℝ) : MeasurePreserving (fly (E := E) t) (freeLaw E) (freeLaw E) := by
  have hm := (free_fly_smooth (E := E) 1 t).continuous.measurable
  refine ⟨hm,?_⟩
  ext A hA
  rw [Measure.map_apply hm hA,freeLaw,Measure.prod_apply_symm (hm hA),Measure.prod_apply_symm hA]
  apply lintegral_congr
  intro v
  exact (measurePreserving_add_right (volume : Measure E) (t • v)).measure_preimage
    ((measurable_id.prodMk measurable_const) hA).nullMeasurableSet

@[expose] noncomputable def freeShift (t : ℝ) : FreeL E →ₗᵢ[ℝ] FreeL E := lift (fly_measure t)

theorem freeShift_ae {g : FreeL E} {φ : Phase E → ℝ} (h : ⇑g =ᵐ[freeLaw E] φ) (t : ℝ) :
    ⇑(freeShift t g) =ᵐ[freeLaw E] φ ∘ fly t :=
  (Lp.coeFn_compMeasurePreserving _ (fly_measure t)).trans
    ((fly_measure t).quasiMeasurePreserving.ae h)

theorem freeShift_add (t s : ℝ) (g : FreeL E) :
    freeShift t (freeShift s g) = freeShift (t+s) g := by
  apply Lp.ext
  have he : ⇑g =ᵐ[freeLaw E] ⇑g := EventuallyEq.rfl
  exact (freeShift_ae (freeShift_ae he s) t).trans
    (by simpa only [Function.comp_def,fly_add] using (freeShift_ae he (t+s)).symm)

theorem freeShift_zero (g : FreeL E) : freeShift 0 g = g := by
  apply Lp.ext
  simpa [Function.comp_def,fly] using freeShift_ae (g := g) (φ := g) EventuallyEq.rfl 0

theorem freeShift_pair (g h : FreeL E) (t : ℝ) : ⟪g, freeShift t h⟫ = ⟪h, freeShift (-t) g⟫ := by
  rw [← (freeShift (-t)).inner_map_map g (freeShift t h),freeShift_add,neg_add_cancel,freeShift_zero,real_inner_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flightD_cont {φ : Phase E → ℝ} (hf : ContDiff ℝ 1 φ) : Continuous (flightD φ) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_snd.prodMk continuous_const)

theorem freeShift_test {φ : Phase E → ℝ} (hf : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    {g h : FreeL E} (hg : ⇑g =ᵐ[freeLaw E] φ) (hh : ⇑h =ᵐ[freeLaw E] flightD φ) (t : ℝ) :
    FreeTest ∞ (freeShift t g) (freeShift t h) := by
  refine ⟨φ ∘ fly t,hf.comp (free_fly_smooth _ t),?_,freeShift_ae hg t,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (hk.isCompact.image (free_fly_smooth 1 (-t)).continuous)
    intro z hz
    exact ⟨fly t z,subset_closure hz,by rw [fly_add, add_neg_cancel]; simp [fly]⟩
  apply (freeShift_ae hh t).trans
  refine ae_of_all _ fun z => ?_
  have h₁ := flightD_deriv ((hf.comp (free_fly_smooth _ t)).of_le (by simp)) z 0
  have h₂ := (flightD_deriv (hf.of_le (by simp)) z (0+t)).comp 0
    ((hasDerivAt_id' (0:ℝ)).add_const t)
  simp only [Function.comp_def,fly_add,zero_add,mul_one] at h₁ h₂
  simpa [fly,Function.comp_def] using h₂.unique h₁

theorem freeShift_deriv {g h : FreeL E} (hgh : FreeTest 1 g h) (u : FreeL E) (t : ℝ) :
    HasDerivAt (fun s => ⟪u, freeShift s g⟫) ⟪u, freeShift t h⟫ t := by
  obtain ⟨φ,hf,hk,hg,hh⟩ := hgh
  have hp (x : FreeL E) (ψ : Phase E → ℝ) (he : ⇑x =ᵐ[freeLaw E] ψ) (s : ℝ) :
      ⟪u, freeShift s x⟫ = ∫ z, u z * ψ (fly s z) ∂freeLaw E := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [freeShift_ae he s] with z hz
    rw [Real.inner_apply,hz]
    rfl
  simp_rw [hp g φ hg,hp h (flightD φ) hh]
  have hd := flightD_cont hf
  have hdk := flightD_support hk
  obtain ⟨C,hC⟩ := hdk.exists_bound_of_continuous hd
  let K := (Icc (t-1) (t+1) ×ˢ tsupport (flightD φ)).image
    (fun p : ℝ × Phase E => fly (-p.1) p.2)
  have hK : IsCompact K := (isCompact_Icc.prod hdk.isCompact).image (by unfold fly; fun_prop)
  let δ := K.indicator (fun _ => C)
  have hδ : MemLp δ 2 (freeLaw E) := memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet C
    (Or.inr hK.measure_lt_top.ne)
  have hm (s : ℝ) := (free_fly_smooth (E := E) 1 s).continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := freeLaw E)
    (F := fun s z => u z * φ (fly s z))
    (F' := fun s z => u z * flightD φ (fly s z))
    (bound := fun z => ‖u z‖ * δ z)
    (Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s =>
      (Lp.memLp u).aestronglyMeasurable.mul (hf.continuous.comp (hm s)).aestronglyMeasurable
  · exact (Lp.memLp u).integrable_mul ((Lp.memLp (freeShift t g)).ae_eq (freeShift_ae hg t))
  · exact (Lp.memLp u).aestronglyMeasurable.mul (hd.comp (hm t)).aestronglyMeasurable
  · refine ae_of_all _ fun z s hs => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hz : z ∈ K
    · rw [show δ z = C from indicator_of_mem hz _]
      exact hC _
    have he : flightD φ (fly s z) = 0 := by
      by_contra h
      apply hz
      refine ⟨(s,fly s z),⟨hs,subset_closure h⟩,?_⟩
      change fly (-s) (fly s z) = z
      rw [fly_add,add_neg_cancel]
      simp [fly]
    simp [δ,hz,he]
  · exact (Lp.memLp u).norm.integrable_mul hδ
  exact ae_of_all _ fun z s _ => (flightD_deriv hf z s).const_mul _

end BPS.Blocks
