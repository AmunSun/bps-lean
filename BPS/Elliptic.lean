module

public import BPS.GradientSpace

/-! Weak Poisson gradient by extension and Hilbert space adjunction. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Flow Weighted

variable [IsProbabilityMeasure (law volume b.U)]

@[expose] noncomputable def derivMap : b.testPairs →ₗ[ℝ] b.VelL :=
  (LinearMap.snd ℝ b.PosL b.VelL).comp b.testPairs.subtype

noncomputable abbrev Grad := (LinearMap.range b.derivMap).topologicalClosure

@[expose] noncomputable def embedGrad : b.testPairs →ₗ[ℝ] b.Grad :=
  b.derivMap.codRestrict b.Grad (fun x => (LinearMap.range b.derivMap).le_topologicalClosure
    (LinearMap.mem_range_self _ x))

omit [CompleteSpace D] in
theorem denseGrad : DenseRange b.embedGrad := by
  let s := LinearMap.range b.derivMap
  have h : DenseRange (inclusion (show (s : Set b.VelL) ⊆ b.Grad from s.le_topologicalClosure)) :=
    (denseRange_inclusion_iff _).mpr subset_rfl
  apply h.mono
  rintro _ ⟨⟨_,x,rfl⟩,rfl⟩
  exact ⟨x,rfl⟩

@[expose] noncomputable def inverseCore (a : ℝ) : b.testPairs →ₗ[ℝ] b.PosL :=
  √a • (LinearMap.fst ℝ b.PosL b.VelL).comp b.testPairs.subtype

@[expose] noncomputable def potential (a : ℝ) : b.Grad →L[ℝ] b.PosL :=
  (b.inverseCore a).extendOfNorm b.embedGrad

variable {a : ℝ}

theorem potential_core_bound (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (p : b.testPairs) : ‖b.inverseCore a p‖ ≤ 1 * ‖b.embedGrad p‖ := by
  change ‖√a • p.val.1‖ ≤ 1 * ‖p.val.2‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),one_mul]
  exact b.test_gap ha hpi hz p

theorem potential_bound (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x) :
    ‖b.potential a‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le b.denseGrad zero_le_one (b.potential_core_bound ha hpi hz)

@[expose] noncomputable def poisson (a : ℝ) : b.PosL →L[ℝ] b.VelL :=
  let _ : CompleteSpace b.Grad := (LinearMap.range b.derivMap).isClosed_topologicalClosure.completeSpace_coe
  b.Grad.subtypeL.comp (ContinuousLinearMap.adjoint (b.potential a))

theorem poisson_gap (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (f : b.PosL) : ‖b.poisson a f‖ ≤ ‖f‖ := by
  let _ : CompleteSpace b.Grad := (LinearMap.range b.derivMap).isClosed_topologicalClosure.completeSpace_coe
  have hn : ‖ContinuousLinearMap.adjoint (b.potential a)‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact b.potential_bound ha hpi hz
  exact ((ContinuousLinearMap.adjoint (b.potential a)).le_of_opNorm_le hn f).trans_eq (one_mul _)

/-- The scaled solution belongs to the closure of velocity gradients and
solves the weak equation against every centered test pair. -/
theorem poisson_weak (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (f : b.PosL) : b.poisson a f ∈ b.Grad ∧
    ∀ p : b.testPairs, ⟪b.poisson a f,p.val.2⟫ = √a * ⟪f,p.val.1⟫ := by
  let _ : CompleteSpace b.Grad := (LinearMap.range b.derivMap).isClosed_topologicalClosure.completeSpace_coe
  refine ⟨(ContinuousLinearMap.adjoint (b.potential a) f).property,?_⟩
  intro p
  change ⟪ContinuousLinearMap.adjoint (b.potential a) f,b.embedGrad p⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left,potential,
    LinearMap.extendOfNorm_eq b.denseGrad ⟨1,b.potential_core_bound ha hpi hz⟩]
  exact real_inner_smul_right _ _ _

@[expose] noncomputable def gradProj : b.VelL →L[ℝ] b.VelL :=
  let _ : CompleteSpace b.Grad := (LinearMap.range b.derivMap).isClosed_topologicalClosure.completeSpace_coe
  b.Grad.starProjection

omit [CompleteSpace D] in
theorem gradProj_bound (g : b.VelL) : ‖b.gradProj g‖ ≤ ‖g‖ := by
  let _ : CompleteSpace b.Grad := (LinearMap.range b.derivMap).isClosed_topologicalClosure.completeSpace_coe
  exact (b.gradProj.le_of_opNorm_le b.Grad.starProjection_norm_le g).trans_eq (one_mul _)

end BPS.Blocks
