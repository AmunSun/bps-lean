module

public import BPS.PhaseCoreFree
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! The maximal distributional domain is the closure of the smooth core. -/

public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace BPS.Blocks

open Flow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

@[expose] def FreeWeak (x v : FreeL E) : Prop :=
  ∀ g h, FreeTest ∞ g h → ⟪v,g⟫ = ⟪x,h⟫

theorem free_weak_deriv {x v : FreeL E} (hx : FreeWeak x v) (u : FreeL E) (t : ℝ) :
    HasDerivAt (fun s => ⟪x,freeShift s u⟫) ⟪v,freeShift t u⟫ t := by
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp
    (Lp.dense_hasCompactSupport_contDiff (p := 2) (by norm_num) u)
  have hd (n : ℕ) (s : ℝ) : HasDerivAt (fun r => ⟪x,freeShift r (g n)⟫) ⟪v,freeShift s (g n)⟫ s := by
    obtain ⟨φ,he,hk,hf⟩ := hg n
    have hf' := hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    have hm : MemLp (flightD φ) 2 (freeLaw E) :=
      (flightD_cont hf').memLp_of_hasCompactSupport (flightD_support hk)
    rw [hx _ _ (freeShift_test hf hk he hm.coeFn_toLp s)]
    exact freeShift_deriv ⟨φ,hf',hk,he,hm.coeFn_toLp⟩ x s
  have hu : TendstoUniformly (fun n s => ⟪v,freeShift s (g n)⟫) (fun s => ⟪v,freeShift s u⟫) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h : Tendsto (fun n => ‖v‖ * ‖u - g n‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := u)).sub ht).norm.const_mul ‖v‖
    filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn s
    rw [dist_eq_norm,← inner_sub_right,← map_sub]
    exact lt_of_le_of_lt ((norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map])) hn
  exact hasDerivAt_of_tendstoUniformly hu (Eventually.of_forall hd) (fun s =>
    tendsto_const_nhds.inner (((freeShift s).continuous.tendsto _).comp ht)) t

theorem free_ibp {x v u w : FreeL E} (hx : FreeWeak x v) (hu : FreeWeak u w) :
    ⟪v,u⟫ = -⟪w,x⟫ := by
  have hd := free_weak_deriv hx u 0
  have he := (free_weak_deriv hu x (-0)).comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
  simp only [Function.comp_def,neg_zero,freeShift_zero,mul_neg,mul_one] at he
  simp only [freeShift_zero] at hd
  simp_rw [freeShift_pair x u] at hd
  exact hd.unique he

theorem free_test_ibp {g h u w : FreeL E} (hg : FreeTest 1 g h) (hu : FreeTest 1 u w) :
    ⟪g,w⟫ = -⟪u,h⟫ := by
  have hd := freeShift_deriv hu g 0
  have he := (freeShift_deriv hg u (-0)).comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
  simp only [Function.comp_def,neg_zero,freeShift_zero,mul_neg,mul_one] at he
  simp only [freeShift_zero] at hd
  simp_rw [freeShift_pair g u] at hd
  exact hd.unique he

@[expose] noncomputable def freeCore (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Submodule ℝ (FreeL E × FreeL E) where
  carrier := {p | FreeTest ∞ p.1 p.2}
  zero_mem' := by
    change FreeTest ∞ (0 : FreeL E) 0
    refine ⟨fun _ => 0,contDiff_const,HasCompactSupport.zero,?_,?_⟩
    · exact Lp.coeFn_zero _ _ _
    filter_upwards [Lp.coeFn_zero ℝ 2 (freeLaw E)] with z hz
    rw [hz]
    simp [flightD]
  add_mem' := by
    rintro ⟨g,h⟩ ⟨u,w⟩ ⟨φ,hf,hk,hg,hh⟩ ⟨ψ,hp,hl,hu,hw⟩
    change FreeTest ∞ (g+u) (h+w)
    refine ⟨φ+ψ,hf.add hp,hk.add hl,?_,?_⟩
    · exact (Lp.coeFn_add g u).trans (hg.add hu)
    filter_upwards [Lp.coeFn_add h w,hh,hw] with z hz h₁ h₂
    rw [hz,Pi.add_apply,h₁,h₂,flightD,flightD,flightD,
      fderiv_add (hf.differentiable (by simp) z) (hp.differentiable (by simp) z)]
    rfl
  smul_mem' := by
    rintro r ⟨g,h⟩ ⟨φ,hf,hk,hg,hh⟩
    change FreeTest ∞ (r • g) (r • h)
    refine ⟨fun z => r * φ z,contDiff_const.mul hf,hk.mul_left,?_,?_⟩
    · filter_upwards [Lp.coeFn_smul r g,hg] with z hz he
      simp only [hz,Pi.smul_apply,he,smul_eq_mul]
    filter_upwards [Lp.coeFn_smul r h,hh] with z hz he
    rw [hz,Pi.smul_apply,he,flightD,flightD,
      ((hf.differentiable (by simp) z).hasFDerivAt.const_mul r).fderiv]
    rfl

/-- No boundary condition at infinity: distributional free transport
is in the graph closure of the smooth compact test operator. -/
theorem free_closure {x v : FreeL E} (hx : FreeWeak x v) :
    (x,-v) ∈ closure ((freeCore E) : Set (FreeL E × FreeL E)) := by
  let K := (freeCore E).topologicalClosure
  have : IsClosed (K : Set (FreeL E × FreeL E)) := isClosed_closure
  change (x,-v) ∈ K
  rw [← Submodule.Quotient.mk_eq_zero]
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro f
  let L := f.comp K.mkQL
  let i := ContinuousLinearMap.inl ℝ (FreeL E) (FreeL E)
  let j := ContinuousLinearMap.inr ℝ (FreeL E) (FreeL E)
  let a := (InnerProductSpace.toDual ℝ (FreeL E)).symm (L.comp i)
  let b := (InnerProductSpace.toDual ℝ (FreeL E)).symm (L.comp j)
  have he (u w : FreeL E) : L (u,w) = ⟪a,u⟫ + ⟪b,w⟫ := by
    have ha : ⟪a,u⟫ = L (i u) := by
      change (InnerProductSpace.toDual ℝ _ a) u = _
      unfold a
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    have hb : ⟪b,w⟫ = L (j w) := by
      change (InnerProductSpace.toDual ℝ _ b) w = _
      unfold b
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    rw [ha,hb,← map_add]
    simp [i,j]
  have hb : FreeWeak b (-a) := by
    intro u w hu
    have hh : (u,w) ∈ K := (freeCore E).le_topologicalClosure hu
    have hz : L (u,w) = 0 := by
      change f (Submodule.Quotient.mk (u,w) : _ ⧸ K) = 0
      have hz : (Submodule.Quotient.mk (u,w) : _ ⧸ K) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact hh
      rw [hz,map_zero]
    rw [he] at hz
    rw [inner_neg_left]
    linarith
  change L (x,-v) = 0
  have h := free_ibp hx hb
  rw [inner_neg_left,neg_neg,real_inner_comm b] at h
  rw [he,inner_neg_right,h,add_neg_cancel]

end BPS.Blocks
