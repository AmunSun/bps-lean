module

public import BPS.TransportBound
public import BPS.Elliptic

/-! Convolving a distribution annihilating the range of I + L. -/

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


@[expose] noncomputable def smear (f k : E → ℝ) := f ⋆[lsmul ℝ ℝ, volume] k

theorem smear_smooth (hf : LocallyIntegrable f) (hk : SecondOrder.Test k) :
    ContDiff ℝ ∞ (smear f k) :=
  hk.compact.contDiff_convolution_right (lsmul ℝ ℝ) hf hk.smooth

theorem smear_part (hf : LocallyIntegrable f) (hk : SecondOrder.Test k) (v : E) :
    part v (smear f k) = smear f (part v k) := by
  funext x
  rw [part,smear,(hk.compact.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf
    (hk.smooth.of_le (by simp)) x).fderiv,convolution_def]
  have h := (hk.compact.fderiv ℝ).convolutionExists_right
    ((lsmul ℝ ℝ (E := ℝ)).precompR E) hf (hk.smooth.continuous_fderiv (by simp)) x
  rw [ContinuousLinearMap.integral_apply h]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem reflected_test (hk : SecondOrder.Test k) (x : E) :
    SecondOrder.Test (fun y => k (x-y)) := by
  refine ⟨hk.smooth.comp (contDiff_const.sub contDiff_id),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (hk.compact.isCompact.image
    (show Continuous (fun y => x-y) by fun_prop))
  intro y hy
  exact ⟨x-y,subset_closure (show x-y ∈ Function.support k from hy),sub_sub_cancel _ _⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem reflected_part (hk : SecondOrder.Test k) (x v : E) :
    part v (fun y => k (x-y)) = fun y => -part v k (x-y) := by
  funext y
  have hd := (hk.smooth.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  unfold part
  erw [hd.fderiv]
  simp

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem reflected_twice (hk : SecondOrder.Test k) (x v y : E) :
    part v (part v (fun z => k (x-z))) y = part v (part v k) (x-y) := by
  rw [reflected_part hk]
  change part v (-(fun z => part v k (x-z))) y = _
  rw [part,fderiv_neg,neg_apply]
  change -part v (fun z => part v k (x-z)) y = _
  rw [reflected_part (hk.partial v),neg_neg]

@[expose] noncomputable def component (v x : E) := ⟪v,b.G x⟫

@[expose] noncomputable def current (f k : E → ℝ) (v : E) :=
  part v (smear f k) + smear (fun y => f y * b.component v y) k

omit [MeasurableSpace E] [BorelSpace E] in
theorem component_cont (v : E) : Continuous (b.component v) :=
  continuous_const.inner b.continuous_G

theorem component_int (hf : LocallyIntegrable f) (v : E) :
    LocallyIntegrable (fun y => f y * b.component v y) :=
  hf.mul_continuous (b.component_cont v)

theorem current_smooth (hf : LocallyIntegrable f) (hk : SecondOrder.Test k) (v : E) :
    ContDiff ℝ ∞ (b.current f k v) :=
  (part_smooth (smear_smooth hf hk) v).add (smear_smooth (b.component_int hf v) hk)

theorem current_part (hf : LocallyIntegrable f) (hk : SecondOrder.Test k) (v x : E) :
    part v (b.current f k v) x =
    smear f (part v (part v k)) x + smear (fun y => f y * b.component v y) (part v k) x := by
  have h := (part_smooth (smear_smooth hf hk) v).differentiable (by simp) x
  have h' := (smear_smooth (b.component_int hf v) hk).differentiable (by simp) x
  rw [current,part,fderiv_add h h',add_apply]
  change part v (part v (smear f k)) x + part v (smear (fun y => f y * b.component v y) k) x = _
  rw [smear_part hf hk,smear_part hf (hk.partial v),smear_part (b.component_int hf v) hk]

omit [MeasurableSpace E] [BorelSpace E] in
theorem reflected_L (hk : SecondOrder.Test k) (x y : E) :
    b.positionL e (fun z => k (x-z)) y =
      -∑ i, (part (e i) (part (e i) k) (x-y) + b.component (e i) y * part (e i) k (x-y)) := by
  have he : part (b.G y) k (x-y) = ∑ i, b.component (e i) y * part (e i) k (x-y) := by
    have hp := congrArg (fderiv ℝ k (x-y)) (e.sum_repr' (b.G y))
    simp only [map_sum,map_smul,smul_eq_mul] at hp
    exact hp.symm
  unfold positionL lap
  simp_rw [reflected_twice hk,reflected_part hk,he,Finset.sum_add_distrib]
  ring

theorem smear_int (hf : LocallyIntegrable f) (hk : SecondOrder.Test k) (x : E) :
    Integrable (fun y => f y * k (x-y)) :=
  hk.compact.convolutionExists_right (lsmul ℝ ℝ) hf hk.smooth.continuous x

/-- A distributional solution of (1 + L)* f = 0 becomes a pointwise
divergence equation. Here f already includes the unnormalized density. -/
theorem smear_equation (hf : LocallyIntegrable f) (hk : SecondOrder.Test k)
    (ho : ∀ g, SecondOrder.Test g → (∫ y, f y * (g y + b.positionL e g y)) = 0) (x : E) :
    smear f k x = ∑ i, part (e i) (b.current f k (e i)) x := by
  let A := fun i y => f y * part (e i) (part (e i) k) (x-y)
  let B := fun i y => f y * b.component (e i) y * part (e i) k (x-y)
  have hi (i) : Integrable (A i) := smear_int hf ((hk.partial _).partial _) x
  have hj (i) : Integrable (B i) := smear_int (b.component_int hf _) (hk.partial _) x
  have hs : Integrable (fun y => ∑ i, (A i y+B i y)) :=
    integrable_finsetSum _ fun i _ => (hi i).add (hj i)
  have he (y) : f y * (k (x-y) + b.positionL e (fun z => k (x-z)) y) =
      f y * k (x-y) - ∑ i, (A i y+B i y) := by
    rw [b.reflected_L e hk,← sub_eq_add_neg,mul_sub,Finset.mul_sum]
    simp only [A,B,mul_add,mul_assoc]

  have hmain := ho (fun y => k (x-y)) (reflected_test hk x)
  rw [integral_congr_ae (ae_of_all _ he)] at hmain
  rw [integral_sub (smear_int hf hk x) hs,sub_eq_zero] at hmain
  have ha (i) : Integrable (fun y => A i y + B i y) := (hi i).add (hj i)
  rw [integral_finsetSum _ (fun i _ => ha i)] at hmain
  refine hmain.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_add (hi i) (hj i),b.current_part hf hk]
  rfl

end BPS.Blocks
