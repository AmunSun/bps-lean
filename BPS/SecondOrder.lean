module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import BPS.GradientSpace

/-! Directional integration by parts on compactly supported smooth functions. -/

public section

open MeasureTheory Set
open scoped ContDiff
namespace BPS.SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f g : E → ℝ}

/-- Directional derivative in a fixed coordinate direction. -/
@[expose] noncomputable def part (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v

structure Test (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.partial (hf : Test f) (v : E) : Test (part v f) := by
  refine ⟨(hf.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (hf.compact.fderiv ℝ).isCompact
  intro z hz
  apply subset_closure
  intro h
  change fderiv ℝ f z = 0 at h
  exact hz (by simp [part,h])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.commute (hf : Test f) (v w : E) :
    part v (part w f) = part w (part v f) := by
  funext x
  have he (u y : E) : part u (part y f) x = fderiv ℝ (fderiv ℝ f) x u y := by
    have hd := ((hf.smooth.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) x).hasFDerivAt
    unfold part
    rw [(hd.clm_apply (hasFDerivAt_const y x (𝕜 := ℝ))).fderiv]
    simp
  rw [he,he]
  exact (hf.smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

theorem Test.product (hf : Test f) (hg : Test g) :
    Integrable (fun x => f x * g x) := by
  apply (hf.smooth.continuous.mul hg.smooth.continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hf.compact.isCompact
  intro x hx
  apply subset_closure
  intro h
  exact hx (by simp [show f x = 0 from h])

theorem Test.ibp (hf : Test f) (hg : Test g) (v : E) :
    (∫ x, f x * part v g x) = - ∫ x, part v f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v)
    ((hf.partial v).product hg) (hf.product (hg.partial v)) (hf.product hg)
    (fun x _ => hf.smooth.differentiable (by simp) x)
    (fun x _ => hg.smooth.differentiable (by simp) x)

/-- The crossed diagonal term is the square of the mixed partial.
Only the compact support of the test function is used at infinity. -/
theorem Test.cross (hf : Test f) (v w : E) :
    (∫ x, part v (part v f) x * part w (part w f) x) =
    ∫ x, (part v (part w f) x)^2 := by
  have h₁ := (hf.partial v).ibp ((hf.partial w).partial w) v
  rw [(hf.partial w).commute v w,(hf.partial v).ibp ((hf.partial w).partial v) w,
    hf.commute w v] at h₁
  simp only [sq]
  linarith only [h₁]


variable {ι : Type*} [Fintype ι]

@[expose] noncomputable def lap (e : ι → E) (f : E → ℝ) (x : E) :=
  ∑ i, part (e i) (part (e i) f) x

@[expose] noncomputable def hessSq (e : ι → E) (f : E → ℝ) (x : E) :=
  ∑ i, ∑ j, (part (e i) (part (e j) f) x)^2

/-- For an orthonormal basis this gives the Euclidean Hessian estimate
without Fourier analysis. The algebra also holds for any finite family. -/
theorem Test.hessian (hf : Test f) (e : ι → E) :
    (∫ x, hessSq e f x) = ∫ x, (lap e f x)^2 := by
  let a := fun i j => part (e i) (part (e j) f)
  have ha (i j) : Test (a i j) := (hf.partial _).partial _
  have hi (i j) : Integrable (fun x => a i j x ^ 2) := by
    simp_rw [sq]
    exact (ha i j).product (ha i j)
  have hj (i j) := (ha i i).product (ha j j)
  have he (x) : lap e f x ^ 2 = ∑ i, ∑ j, a i i x * a j j x := by
    rw [lap,sq,Finset.sum_mul]
    simp only [Finset.mul_sum,a]
  simp_rw [he]
  change (∫ x, ∑ i, ∑ j, (a i j x)^2) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hj i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j),integral_finsetSum _ (fun j _ => hj i j)]
  exact Finset.sum_congr rfl fun j _ => (hf.cross (e i) (e j)).symm


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.mul (hf : Test f) (hg : ContDiff ℝ ∞ g) :
    Test (fun x => f x * g x) := by
  refine ⟨hf.smooth.mul hg,?_⟩
  apply HasCompactSupport.of_support_subset_isCompact hf.compact.isCompact
  intro x hx
  apply subset_closure
  intro h
  exact hx (by simp [show f x = 0 from h])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.sub (hf : Test f) (hg : Test g) :
    Test (fun x => f x - g x) := ⟨hf.smooth.sub hg.smooth,hf.compact.sub hg.compact⟩

theorem Test.int (hf : Test f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

end BPS.SecondOrder
