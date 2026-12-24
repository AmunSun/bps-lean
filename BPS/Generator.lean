module

public import BPS.Backward

/-! The simulated process has the BPS generator on compactly supported C¹ functions. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}


open Flow Weighted Filter
open scoped Topology

@[expose] noncomputable def flightD (φ : Phase E → ℝ) (z : Phase E) :=
  fderiv ℝ φ z (z.2,0)

@[expose] noncomputable def reflectionTerm (φ : Phase E → ℝ) (z : Phase E) :=
  b.rate z * (φ (b.turn z) - φ z)

@[expose] noncomputable def generator (γ : ℝ) (φ : Phase E → ℝ) (z : Phase E) :=
  flightD φ z + γ * ((∫ w, φ (z.1,w) ∂stdGaussian E) - φ z) + b.reflectionTerm φ z

variable {φ : Phase E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem reflection_support (hk : HasCompactSupport φ) :
    HasCompactSupport (b.reflectionTerm φ) := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Phase E)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phase E) R)
  intro z hz
  by_contra h
  have hn : b.turn z ∉ Metric.closedBall (0 : Phase E) R := by
    simpa [Metric.mem_closedBall,Prod.norm_def,turn,Geometry.speed] using h
  have h₁ : φ z = 0 := by
    by_contra he
    exact h (hR (subset_closure (show z ∈ Function.support φ from he)))
  have h₂ : φ (b.turn z) = 0 := by
    by_contra he
    exact hn (hR (subset_closure (show b.turn z ∈ Function.support φ from he)))
  exact hz (by simp [reflectionTerm,h₁,h₂])

omit [MeasurableSpace E] [BorelSpace E] in
theorem reflection_cont (hc : Continuous φ) (hk : HasCompactSupport φ) :
    Continuous (b.reflectionTerm φ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : b.G z.1 = 0
  · have hz : b.rate z = 0 := by simp [rate,signed,h]
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
    have ht : Tendsto (fun y => ‖b.rate y‖ * (B+B)) (𝓝 z) (𝓝 0) := by
      simpa [hz] using (b.rate_cont.tendsto z).norm.mul_const (B+B)
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero,show b.reflectionTerm φ z = 0 by
      simp [reflectionTerm,hz]]
    simp only [sub_zero]
    apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => norm_nonneg _)
    refine Eventually.of_forall fun y => ?_
    rw [reflectionTerm,norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hB _) (hB _))) (norm_nonneg _)
  have hG := b.continuous_G
  have hn : ‖b.G z.1‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  have ht : ContinuousAt b.turn z := by
    unfold turn Geometry.reflect
    fun_prop (disch := exact hn)
  exact b.rate_cont.continuousAt.mul ((hc.continuousAt.comp ht).sub hc.continuousAt)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flightD_support (hk : HasCompactSupport φ) : HasCompactSupport (flightD φ) := by
  apply HasCompactSupport.of_support_subset_isCompact (hk.fderiv ℝ).isCompact
  intro z hz
  apply subset_closure
  intro h
  change fderiv ℝ φ z = 0 at h
  exact hz (by simp [flightD,h])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flightD_deriv (hf : ContDiff ℝ 1 φ) (z : Phase E) (t : ℝ) :
    HasDerivAt (fun u => φ (fly u z)) (flightD φ (fly t z)) t := by
  have hd : HasDerivAt (fun u => fly u z) (z.2,0) t := by
    have h : HasDerivAt (fun u : ℝ => z.1 + u • z.2) z.2 t := by
      simpa using ((hasDerivAt_id' t).smul_const z.2).const_add z.1
    exact h.prodMk (hasDerivAt_const _ _)
  exact ((hf.differentiable one_ne_zero (fly t z)).hasFDerivAt.comp_hasDerivAt t hd)

theorem compact_probe (γ : ℝ) (hf : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) :
    ∃ B C : ℝ, b.Probe γ B C φ (flightD φ) (b.generator γ φ) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hf.continuous
  have hd : Continuous (flightD φ) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_snd.prodMk continuous_const)
  obtain ⟨R,hR⟩ := (flightD_support hk).exists_bound_of_continuous hd
  have hr := b.reflection_cont hf.continuous hk
  obtain ⟨S,hS⟩ := (b.reflection_support hk).exists_bound_of_continuous hr
  let m (z : Phase E) := ∫ w, φ (z.1,w) ∂stdGaussian E
  have hm : Continuous m := continuous_of_dominated
    (fun z => (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun z => ae_of_all _ fun w => hB (z.1,w)) (integrable_const B)
    (ae_of_all _ fun _ => hf.continuous.comp (continuous_fst.prodMk continuous_const))
  refine ⟨B,R+‖γ‖*(B+B)+S,hf.continuous,hd,?_,hB,?_,flightD_deriv hf,fun _ => rfl⟩
  · exact (hd.add (continuous_const.mul (hm.sub hf.continuous))).add hr
  intro z
  have h : ‖m z‖ ≤ B := by
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := stdGaussian E) (f := fun w => φ (z.1,w))
        (ae_of_all _ fun w => hB _))
  rw [← Real.norm_eq_abs,generator]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hR _) ?_)) (hS _))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h (hB _))) (norm_nonneg _)

variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] (c : b.Initial ρ γ)

/-- Distributional generator equation in physical time. The density is
differentiated in normalized time, accounting for the factor √a. -/
theorem Initial.weak_generator {a δ t : ℝ} (ha : 0 < a) (hδ : 0 < δ) (ht : 0 < t)
    (hf : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) :
    √a * (∫ z, c.velocity a δ t z * φ z ∂b.phaseLaw) =
      ∫ z, c.averaged a δ t z * b.generator γ φ z ∂b.phaseLaw := by
  have := c.probability
  obtain ⟨B,C,p⟩ := b.compact_probe γ hf hk
  have hφ : MemLp φ 2 b.phaseLaw := MemLp.of_bound p.cont.aestronglyMeasurable B
    (ae_of_all _ p.bound)
  have hL : MemLp (b.generator γ φ) 2 b.phaseLaw := MemLp.of_bound p.gen.aestronglyMeasurable C
    (ae_of_all _ p.cost)
  have h := c.weak_probe p hφ.coeFn_toLp hL.coeFn_toLp ha hδ ht
  rw [real_inner_smul_left,L2.inner_def,L2.inner_def] at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    apply integral_congr_ae
    filter_upwards [hφ.coeFn_toLp] with z hz
    rw [hz,Real.inner_apply,mul_comm]
  apply integral_congr_ae
  filter_upwards [hL.coeFn_toLp] with z hz
  rw [hz,Real.inner_apply,mul_comm]

omit [CompleteSpace D] [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem lift_push_mass {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {σ : Measure Z}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {f : X → Y} {g : X → Z} (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g μ σ)
    (x : Space ν) :
    (∫ z, push hg (lift hf x) z ∂σ) = ∫ y, x y ∂ν := by
  have h (s : X → Z) (hs : MeasurePreserving s μ σ) (y : Space μ) :
      (∫ z, push hs y z ∂σ) = ∫ z, y z ∂μ := by
    simpa only [preimage_univ,setIntegral_univ] using push_integral hs y MeasurableSet.univ
  rw [h g hg]
  simpa only [push_lift,preimage_univ,setIntegral_univ] using
    (push_integral hf (lift hf x) MeasurableSet.univ).symm

theorem Initial.mean_zero (a δ t : ℝ) :
    (∫ z, c.averaged a δ t z ∂b.phaseLaw) = 0 := by
  have := c.probability
  have hm (s : ℝ) (x : b.VelL) :
      (∫ z, c.evolve s x z ∂b.phaseLaw) = ∫ z, x z ∂b.phaseLaw :=
    lift_push_mass (b.start_map c.positive) (c.read_map s) _
  have hi : (∫ z, lift b.position_map c.base z ∂b.phaseLaw) = ∫ z, c.base z ∂law volume b.U := by
    simpa only [push_lift,preimage_univ,setIntegral_univ] using
      (push_integral b.position_map (lift b.position_map c.base) MeasurableSet.univ).symm
  rw [Initial.averaged,hm,Initial.mean,lift_push_mass,hi]
  have he : ⇑c.base =ᵐ[law volume b.U] Endpoint.error ρ (law volume b.U) :=
    (seed_mem c.ac c.finite).coeFn_toLp
  rw [integral_congr_ae he]
  simpa only [Endpoint.error,setIntegral_univ,probReal_univ,sub_self] using error_integral c.ac univ

end BPS.Blocks
