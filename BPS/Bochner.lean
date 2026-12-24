module

public import BPS.SecondOrder
public import Mathlib.Analysis.Convex.Deriv

/-! Integrated Bochner identity for smooth potentials and compact tests. -/

public section
open Real MeasureTheory Set
open scoped ContDiff
namespace BPS.SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f g V : E → ℝ}


@[expose] noncomputable def adj (V : E → ℝ) (v : E) (f : E → ℝ) (x : E) :=
  f x * part v V x - part v f x

@[expose] noncomputable def weight (V : E → ℝ) (x : E) := exp (-V x)

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weight_smooth (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (weight V) :=
  hV.neg.exp

theorem part_smooth (hV : ContDiff ℝ ∞ V) (v : E) : ContDiff ℝ ∞ (part v V) :=
  (hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem Test.adjoint (hf : Test f) (hV : ContDiff ℝ ∞ V) (v : E) : Test (adj V v f) :=
  (hf.mul (part_smooth hV v)).sub (hf.partial v)

theorem part_weight (hV : ContDiff ℝ ∞ V) (hf : Test f) (v x : E) :
    part v (fun y => f y * weight V y) x = -(adj V v f x * weight V x) := by
  have hd := (hf.smooth.differentiable (by simp) x).hasFDerivAt
  have hv := (hV.differentiable (by simp) x).hasFDerivAt
  unfold part weight
  erw [(hd.mul hv.neg.exp).fderiv]
  simp [adj,part]
  ring

theorem Test.commutator (hf : Test f) (hV : ContDiff ℝ ∞ V) (v w x : E) :
    part v (adj V w f) x = adj V w (part v f) x + f x * part v (part w V) x := by
  have hd := (hf.smooth.differentiable (by simp) x).hasFDerivAt
  have hv := ((part_smooth hV w).differentiable (by simp) x).hasFDerivAt
  have hg := ((hf.partial w).smooth.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (fun y => f y * part w V y - part w f y) x v = _
  erw [((hd.mul hv).sub hg).fderiv,adj,hf.commute w v]
  simp [part]
  ring

end

theorem Test.weighted_ibp (hf : Test f) (hg : Test g) (hV : ContDiff ℝ ∞ V) (v : E) :
    (∫ x, adj V v f x * weight V x * g x) =
      ∫ x, f x * weight V x * part v g x := by
  rw [(hf.mul (weight_smooth hV)).ibp hg v]
  simp_rw [part_weight hV hf,neg_mul,integral_neg,neg_neg]


theorem Test.weighted_cross (hf : Test f) (hV : ContDiff ℝ ∞ V) (v w : E) :
    (∫ x, adj V v (part v f) x * weight V x * adj V w (part w f) x) =
      (∫ x, (part v (part w f) x)^2 * weight V x) +
      ∫ x, part v f x * weight V x * (part w f x * part v (part w V) x) := by
  have hv := hf.partial v
  have hw := hf.partial w
  have hvw := hw.partial v
  have hW := hv.mul (weight_smooth hV)
  have hu := hw.mul (part_smooth (part_smooth hV w) v)
  rw [hv.weighted_ibp (hw.adjoint hV w) hV v]
  simp_rw [hw.commutator hV v w,mul_add]
  rw [integral_add (hW.product (hvw.adjoint hV w)) (hW.product hu)]
  congr 1
  have he := hvw.weighted_ibp hv hV w
  rw [hf.commute w v] at he
  refine Eq.trans ?_ (he.trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun x => by ring)
  exact integral_congr_ae (ae_of_all _ fun x => by ring)


variable {ι : Type*} [Fintype ι]

@[expose] noncomputable def weightedLap (e : ι → E) (V f : E → ℝ) (x : E) :=
  ∑ i, adj V (e i) (part (e i) f) x

@[expose] noncomputable def curvature (e : ι → E) (V f : E → ℝ) (x : E) :=
  ∑ i, ∑ j, part (e i) f x * weight V x * (part (e j) f x * part (e i) (part (e j) V) x)

theorem double_int (F : ι → ι → E → ℝ) (h : ∀ i j, Integrable (F i j)) :
    (∫ x, ∑ i, ∑ j, F i j x) = ∑ i, ∑ j, ∫ x, F i j x := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => h i j)

/-- Integrated Bochner identity with the full curvature remainder. -/
theorem Test.bochner (hf : Test f) (hV : ContDiff ℝ ∞ V) (e : ι → E) :
    (∫ x, weightedLap e V f x ^ 2 * weight V x) =
      (∫ x, hessSq e f x * weight V x) + ∫ x, curvature e V f x := by
  let u := fun i => part (e i) f
  let a := fun i => adj V (e i) (u i)
  let H := fun i j => part (e i) (u j)
  let F := fun i j x => a i x * weight V x * a j x
  let G := fun i j x => H i j x ^ 2 * weight V x
  let J := fun i j x => u i x * weight V x * (u j x * part (e i) (part (e j) V) x)
  have hu (i) : Test (u i) := hf.partial _
  have ha (i) : Test (a i) := (hu i).adjoint hV _
  have hh (i j) : Test (H i j) := (hu j).partial _
  have hw := weight_smooth hV
  have hF (i j) : Integrable (F i j) := ((ha i).mul hw).product (ha j)
  have hG (i j) : Integrable (G i j) := by
    simp only [G,sq]
    exact (((hh i j).mul (hh i j).smooth).mul hw).int
  have hJ (i j) : Integrable (J i j) :=
    ((hu i).mul hw).product ((hu j).mul (part_smooth (part_smooth hV _) _))
  have he (x) : weightedLap e V f x ^ 2 * weight V x = ∑ i, ∑ j, F i j x := by
    change (∑ i, a i x)^2 * weight V x = _
    rw [sq,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by unfold F; ring
  have hs (x) : hessSq e f x * weight V x = ∑ i, ∑ j, G i j x := by
    simp only [hessSq,Finset.sum_mul,G,H,u]
  simp_rw [he,hs]
  rw [double_int F hF,double_int G hG,show curvature e V f = fun x => ∑ i, ∑ j, J i j x from rfl,
    double_int J hJ,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hf.weighted_cross hV (e i) (e j)


section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem part_nonneg (hV : ContDiff ℝ ∞ V) (hc : ConvexOn ℝ univ V) (v x : E) :
    0 ≤ part v (part v V) x := by
  let r (t : ℝ) := x + t • v
  have hd (t : ℝ) : HasDerivAt r v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h : ConvexOn ℝ univ (V ∘ r) := by
    refine ⟨convex_univ,?_⟩
    intro s _ t _ a b ha hb hab
    have he : r (a • s + b • t) = a • r s + b • r t := by
      simp only [r,smul_add,smul_eq_mul,add_smul,mul_smul]
      rw [add_add_add_comm (a • x),← add_smul,hab,one_smul]
    simp only [Function.comp_apply,he]
    exact hc.2 (mem_univ _) (mem_univ _) ha hb hab
  have h₁ (t : ℝ) : HasDerivAt (V ∘ r) (part v V (r t)) t :=
    (hV.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd t)
  have hm : Monotone (part v V ∘ r) := by
    intro s t hst
    have hx := h.monotoneOn_deriv (fun u _ => (h₁ u).differentiableAt)
      (mem_univ s) (mem_univ t) hst
    rw [(h₁ s).deriv,(h₁ t).deriv] at hx
    exact hx
  have h₂ : HasDerivAt (part v V ∘ r) (part v (part v V) (r 0)) 0 :=
    ((part_smooth hV v).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (hd 0)
  simpa only [h₂.deriv,show r 0 = x by simp [r]] using (hm.deriv_nonneg (x := 0))

theorem curvature_nonneg (hV : ContDiff ℝ ∞ V) (hc : ConvexOn ℝ univ V)
    (e : ι → E) (x : E) : 0 ≤ curvature e V f x := by
  have he (u y : E) : part u (part y V) x = fderiv ℝ (fderiv ℝ V) x u y := by
    have hd := ((hV.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) x).hasFDerivAt
    unfold part
    rw [(hd.clm_apply (hasFDerivAt_const y x (𝕜 := ℝ))).fderiv]
    simp
  let v := ∑ i, part (e i) f x • e i
  have hu := mul_nonneg (part_nonneg hV hc v x) (show 0 ≤ weight V x from (exp_pos _).le)
  refine hu.trans_eq ?_
  simp only [curvature,he,v,map_sum,map_smul,sum_apply,
    smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(hV.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq (e j) (e i)]
  ring

end

theorem Test.weighted_bound (hf : Test f) (hV : ContDiff ℝ ∞ V) (hc : ConvexOn ℝ univ V)
    (e : ι → E) :
    (∫ x, hessSq e f x * weight V x) ≤ ∫ x, weightedLap e V f x ^ 2 * weight V x := by
  rw [hf.bochner hV e]
  exact le_add_of_nonneg_right (integral_nonneg (curvature_nonneg hV hc e))

end BPS.SecondOrder
