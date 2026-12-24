module

public import BPS.PhaseCross
public import BPS.PoissonSequence

/-! Identify the macroscopic derivative with the orthogonal gradient projection. -/

public section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

open Flow Weighted SecondOrder
variable [IsProbabilityMeasure (law volume b.U)]

variable {a γ : ℝ}

omit [CompleteSpace D] in
theorem test_representative (p : b.testPairs) :
    ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ ⇑p.val.1 =ᵐ[law volume b.U] f ∧
      ⇑p.val.2 =ᵐ[b.phaseLaw] veloc f := by
  obtain ⟨_,f,H,hf,hH,he,hj⟩ := p.property
  refine ⟨f,hf,he,hj.trans (ae_of_all _ fun z => ?_)⟩
  change ⟪H z.1,z.2⟫ = veloc f z
  rw [← (hH z.1).gradient,inner_gradient_left]
  rfl

omit [CompleteSpace D] in
theorem grad_odd {x : b.VelL} (hx : x ∈ b.Grad) : lift b.velocity_map x = -x := by
  let A := {y : b.VelL | lift b.velocity_map y = -y}
  have hc : IsClosed A := isClosed_eq (lift b.velocity_map).continuous continuous_id.neg
  have h : (LinearMap.range b.derivMap : Set b.VelL) ⊆ A := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨_,_,_,hj⟩ := b.test_representative p
    exact b.veloc_flip hj
  exact closure_minimal h hc hx

theorem poisson_odd (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (p : b.PosL) : lift b.velocity_map (b.poisson a p) = -b.poisson a p :=
  b.grad_odd (b.poisson_weak ha hpi hz p).1

theorem gradProj_pair (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (p : b.PosL) (x : b.VelL) : ⟪b.poisson a p,b.gradProj x⟫ = ⟪b.poisson a p,x⟫ := by
  let _ : CompleteSpace b.Grad :=
    (LinearMap.range b.derivMap).isClosed_topologicalClosure.completeSpace_coe
  have h := Submodule.starProjection_inner_eq_zero x _ (b.poisson_weak ha hpi hz p).1
  rw [inner_sub_left] at h
  rw [real_inner_comm (b.gradProj x),real_inner_comm x]
  exact (sub_eq_zero.mp h).symm

omit [MeasurableSpace E] [BorelSpace E] in
theorem signedFlight_position {f : E → ℝ} (hf : ContDiff ℝ 1 f) (z : Phase E) :
    b.signedFlight (f ∘ Prod.fst) z = veloc f z := by
  have hd := (hf.differentiable one_ne_zero z.1).hasFDerivAt.comp z
    (hasFDerivAt_fst (𝕜 := ℝ))
  rw [signedFlight,flightD,hd.fderiv]
  simp [turn,veloc,part]

/-- Every test in the graph of the position gradient gives a weak
continuity equation. The test is constant along velocity reflections. -/
theorem phase_macro_pair (ha : 0 < a) {g G S : b.VelL} {φ : Phase E → ℝ}
    (hw : b.PhaseWeak γ g (√a • G)) (hk : HasCompactSupport φ)
    (he : ⇑g =ᵐ[b.phaseLaw] φ) (hs : ⇑S =ᵐ[b.phaseLaw] b.bouncePart a φ)
    (p : b.testPairs) : √a * ⟪push b.position_map G,p.val.1⟫ = ⟪g,p.val.2⟫ := by
  obtain ⟨f,hf,hp,hj⟩ := b.test_representative p
  let w := lift b.position_map p.val.1
  have hw' : ⇑w =ᵐ[b.phaseLaw] f ∘ Prod.fst :=
    (Lp.coeFn_compMeasurePreserving _ b.position_map).trans
      (b.position_map.quasiMeasurePreserving.ae hp)
  have hS : ⟪S,w⟫ = 0 := by
    rw [b.phase_inner hs hw',b.bounce_pair ((Lp.memLp _).ae_eq hs) ((Lp.memLp _).ae_eq hw')]
    simp [jumpTest,jumpRoot,turn]
  have hpw : b.phasePi w = w := by
    change lift b.position_map (push b.position_map (lift b.position_map p.val.1)) = _
    rw [push_lift]
  have h := b.phaseWeak_unbounded ha hw he hk hs (hf.comp contDiff_fst) hw'
  rw [real_inner_smul_left,hS,inner_sub_left,b.phasePi_pair,hpw,sub_self,
    mul_zero,mul_zero,add_zero,add_zero] at h
  have heq : ⟪push b.position_map G,p.val.1⟫ = ⟪G,w⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [heq,h,b.phase_inner he hj]
  exact integral_congr_ae (ae_of_all _ fun z => congrArg (φ z * ·) (b.signedFlight_position hf z))

/-- The Poisson velocity of the position derivative is exactly the
orthogonal projection of the odd part, in dimensionless time. -/
theorem «macro» (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    {g G S : b.VelL} {φ : Phase E → ℝ} (hw : b.PhaseWeak γ g (√a • G))
    (hk : HasCompactSupport φ) (he : ⇑g =ᵐ[b.phaseLaw] φ)
    (hs : ⇑S =ᵐ[b.phaseLaw] b.bouncePart a φ) :
    b.poisson a (push b.position_map G) = b.gradProj ((2:ℝ)⁻¹ • (g - lift b.velocity_map g)) := by
  let _ : CompleteSpace b.Grad :=
    (LinearMap.range b.derivMap).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨hm,hp⟩ := b.poisson_weak ha hpi hz (push b.position_map G)
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal hm
  rw [Grad,Submodule.orthogonal_closure,Submodule.mem_orthogonal']
  rintro _ ⟨p,rfl⟩
  obtain ⟨_,_,_,hj⟩ := b.test_representative p
  change ⟪(2:ℝ)⁻¹ • (g - lift b.velocity_map g) - b.poisson a (push b.position_map G),p.val.2⟫ = 0
  rw [inner_sub_left,hp,b.phase_macro_pair ha hw hk he hs,
    real_inner_comm p.val.2 _,b.odd_pair (b.veloc_flip hj),real_inner_comm g _,sub_self]

end BPS.Blocks
