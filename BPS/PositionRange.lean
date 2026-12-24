module

public import BPS.PositionDense
public import BPS.BounceLimit

/-! The weighted resolvent on compact tests has dense range. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open SecondOrder Weighted Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology
variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {k f : E → ℝ}

variable [IsProbabilityMeasure (law volume b.U)]

omit [CompleteSpace D] in
theorem pos_test_mem (hf : SecondOrder.Test f) : MemLp f 2 (law volume b.U) := by
  obtain ⟨C,hC⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  exact MemLp.of_bound hf.smooth.continuous.aestronglyMeasurable C (ae_of_all _ hC)

omit [IsProbabilityMeasure (law volume b.U)] [MeasurableSpace E] [BorelSpace E] in
theorem pos_add (hf : SecondOrder.Test f) (hk : SecondOrder.Test k) (x : E) :
    b.positionL e (f+k) x = b.positionL e f x + b.positionL e k x := by
  have h {g h : E → ℝ} (hg : SecondOrder.Test g) (hh : SecondOrder.Test h) (v : E) :
      part v (g+h) = part v g + part v h := by
    funext y
    rw [part,fderiv_add (hg.smooth.differentiable (by simp) y)
      (hh.smooth.differentiable (by simp) y)]
    rfl
  simp only [positionL,lap,h hf hk,h (hf.partial _) (hk.partial _),Pi.add_apply,Finset.sum_add_distrib]
  ring

omit [IsProbabilityMeasure (law volume b.U)] [MeasurableSpace E] [BorelSpace E] in
theorem pos_scale (hf : SecondOrder.Test f) (r : ℝ) (x : E) :
    b.positionL e (r • f) x = r * b.positionL e f x := by
  have h {g : E → ℝ} (hg : SecondOrder.Test g) (v : E) :
      part v (r • g) = r • part v g := by
    funext y
    rw [part,((hg.smooth.differentiable (by simp) y).hasFDerivAt.const_smul r).fderiv]
    rfl
  simp only [positionL,lap,h hf,h (hf.partial _),Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_sub]

@[expose] noncomputable def posRange (c : ℝ) : Submodule ℝ b.PosL where
  carrier := {w | ∃ g, SecondOrder.Test g ∧
    ⇑w =ᵐ[law volume b.U] fun x => c*g x + b.positionL e g x}
  zero_mem' := by
    refine ⟨fun _ => 0,⟨contDiff_const,by simp [HasCompactSupport,tsupport,Function.support]⟩,?_⟩
    have he (v : E) : part v (fun _ => (0:ℝ)) = fun _ => 0 := by ext; simp [part]
    simp only [positionL,lap,he,Finset.sum_const_zero,mul_zero,sub_self,add_zero]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro p q ⟨g,hg,hp⟩ ⟨h,hh,hq⟩
    refine ⟨g+h,⟨hg.smooth.add hh.smooth,hg.compact.add hh.compact⟩,?_⟩
    filter_upwards [Lp.coeFn_add p q,hp,hq] with x h₁ h₂ h₃
    simp only [Pi.add_apply,h₁,h₂,h₃,b.pos_add e hg hh]
    ring
  smul_mem' := by
    rintro r p ⟨g,hg,hp⟩
    refine ⟨r • g,⟨contDiff_const.smul hg.smooth,hg.compact.smul_left⟩,?_⟩
    filter_upwards [Lp.coeFn_smul r p,hp] with x h₁ h₂
    simp only [Pi.smul_apply,h₁,h₂,b.pos_scale e hg,smul_eq_mul]
    ring

theorem resolvent_dense (hz : 0 < ∫ x, b.U x) (p : b.PosL) :
    p ∈ (b.posRange e 1).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro w hw
  let F := fun x => b.U x * w x
  have hi : Integrable F := b.raw_integrable hz ((Lp.memLp w).integrable (by norm_num))
  have hs : Integrable (b.squareCost F) := by
    have he : b.squareCost F = fun x => b.U x * (w x)^2 := by
      funext x
      change (exp (-b.V x) * w x)^2 * exp (b.V x) = exp (-b.V x) * (w x)^2
      rw [exp_neg]
      field_simp
    rw [he]
    exact b.raw_integrable hz (Lp.memLp w).integrable_sq
  have hzero : F =ᵐ[volume] fun _ => 0 := by
    apply b.resolvent_unique e hi.locallyIntegrable hs
    intro g hg
    have hu : MemLp (fun x => g x + b.positionL e g x) 2 (law volume b.U) :=
      (b.pos_test_mem hg).add (b.compact_L_mem e hg hz)
    have ht : hu.toLp _ ∈ b.posRange e 1 :=
      ⟨g,hg,by simpa only [one_mul] using hu.coeFn_toLp⟩
    have h := (Submodule.mem_orthogonal _ _).mp hw _ ht
    rw [L2.inner_def] at h
    have he : (∫ x, w x * (g x + b.positionL e g x) ∂law volume b.U) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) h
      filter_upwards [hu.coeFn_toLp] with x hx
      rw [Real.inner_apply,hx,mul_comm]
    have hh := Weighted.weighted_event b.measurable (fun _ => (exp_pos _).le) hz
      MeasurableSet.univ (fun x => w x * (g x + b.positionL e g x))
    simp only [setIntegral_univ,he,← mul_assoc] at hh
    exact (div_eq_zero_iff.mp hh.symm).resolve_right hz.ne'
  have he : w = 0 := by
    have hc : law volume b.U ≪ volume := withDensity_absolutelyContinuous _ _
    apply Lp.ext
    filter_upwards [hc.ae_le hzero,Lp.coeFn_zero ℝ 2 (law volume b.U)] with x hx h
    rw [h]
    exact (mul_eq_zero.mp hx).resolve_left (exp_pos _).ne'
  rw [he,inner_zero_left]

end BPS.Blocks
