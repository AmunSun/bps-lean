module

public import BPS.Bounce

/-! Position Green identities for the actual C¹ proposal. -/

public section

open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
open Weighted SecondOrder


variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) {f g : E → ℝ}

theorem compact_integrand (hf : SecondOrder.Test f) (hg : Continuous g)
    (hz : ∀ x, x ∉ tsupport f → g x = 0) : Integrable g := by
  apply hg.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hf.compact.isCompact
  intro x hx
  by_contra h
  exact hx (hz x h)

theorem green_direction (hf : SecondOrder.Test f) (hg : ContDiff ℝ 1 g) (v : E) :
    (∫ x, adj b.V v f x * weight b.V x * g x) =
      ∫ x, f x * weight b.V x * part v g x := by
  let F := fun x => f x * weight b.V x
  have hV := b.potential_c1
  have hc : ContDiff ℝ 1 F := (hf.smooth.of_le (by simp)).mul hV.neg.exp
  have hd (x) : fderiv ℝ F x v = -(adj b.V v f x * weight b.V x) := by
    have h₁ := (hf.smooth.differentiable (by simp) x).hasFDerivAt
    have h₂ := (hV.differentiable one_ne_zero x).hasFDerivAt
    unfold F weight
    erw [(h₁.mul h₂.neg.exp).fderiv]
    simp [adj,part]
    ring
  have he (x) (hx : x ∉ tsupport f) : F x = 0 ∧ fderiv ℝ F x v = 0 := by
    rw [hd]
    simp [F,adj,part,fderiv_of_notMem_tsupport ℝ hx,image_eq_zero_of_notMem_tsupport hx]
  have h₁ : Integrable (fun x => fderiv ℝ F x v * g x) :=
    compact_integrand hf (((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hg.continuous) (fun x hx => by simp [(he x hx).2])
  have h₂ : Integrable (fun x => F x * fderiv ℝ g x v) :=
    compact_integrand hf (hc.continuous.mul
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)) (fun x hx => by simp [(he x hx).1])
  have h₃ : Integrable (fun x => F x * g x) :=
    compact_integrand hf (hc.continuous.mul hg.continuous) (fun x hx => by simp [(he x hx).1])
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun x _ => hc.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)
  simp_rw [hd,neg_mul,integral_neg,neg_neg] at h
  exact h.symm

theorem green_compact (hf : SecondOrder.Test f) (hg : ContDiff ℝ 1 g) (hz : 0 < ∫ x, b.U x) :
    (∫ x, b.positionL e f x * g x ∂law volume b.U) =
      ∫ x, ⟪gradient f x,gradient g x⟫ ∂law volume b.U := by
  let F := fun i x => adj b.V (e i) (part (e i) f) x * weight b.V x * g x
  let H := fun i x => part (e i) f x * weight b.V x * part (e i) g x
  have hv : Continuous (weight b.V) := Real.continuous_exp.comp b.potential_c1.continuous.neg
  have hf' (i) := (hf.partial (e i)).smooth.continuous
  have hd' (i j) := ((hf.partial (e j)).partial (e i)).smooth.continuous
  have ha (i) : Continuous (part (e i) b.V) :=
    (b.potential_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hb (i) : Continuous (part (e i) g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF (i) : Integrable (F i) := by
    apply compact_integrand hf
    · exact (((((hf' i).mul (ha i)).sub (hd' i i)).mul hv).mul hg.continuous)
    intro x hx
    have h := zero_part hx (e i) (e i)
    simp [F,adj,h.1,h.2]
  have hH (i) : Integrable (H i) := by
    apply compact_integrand hf
    · exact ((hf' i).mul hv).mul (hb i)
    intro x hx
    simp [H,(zero_part hx (e i) (e i)).1]
  have h₁ (x) : b.U x * (b.positionL e f x * g x) = ∑ i, F i x := by
    rw [positionL,← b.position_operator e,weightedLap]
    simp only [F,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change weight b.V x * _ = _
    ring
  have h₂ (x) : b.U x * ⟪gradient f x,gradient g x⟫ = ∑ i, H i x := by
    rw [← e.sum_inner_mul_inner,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (gradient g x) (e i),inner_gradient_left,inner_gradient_left]
    change weight b.V x * (part (e i) f x * part (e i) g x) = _
    unfold H
    ring
  have hw (w : E → ℝ) : (∫ x, w x ∂law volume b.U) =
      (∫ x, b.U x * w x) / (∫ x, b.U x) := by
    simpa only [setIntegral_univ] using Weighted.weighted_event b.measurable
      (fun _ => (exp_pos _).le) hz MeasurableSet.univ w
  rw [hw,hw]
  simp_rw [h₁,h₂]
  rw [integral_finsetSum _ (fun i _ => hF i),integral_finsetSum _ (fun i _ => hH i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => b.green_direction (hf.partial _) hg _

theorem positionL_zero (hf : SecondOrder.Test f) (hz : 0 < ∫ x, b.U x) :
    (∫ x, b.positionL e f x ∂law volume b.U) = 0 := by
  simpa using b.green_compact e hf (contDiff_const (c := (1:ℝ))) hz

theorem green_centered (hf : SecondOrder.Test f) (hg : ContDiff ℝ 1 g) (hz : 0 < ∫ x, b.U x)
    (c : ℝ) :
    (∫ x, b.positionL e f x * (g x - c) ∂law volume b.U) =
      ∫ x, ⟪gradient f x,gradient g x⟫ ∂law volume b.U := by
  have he (x) : gradient (fun y => g y - c) x = gradient g x := by
    have hc : HasGradientAt (fun y => g y - c) (gradient g x) x :=
      (hg.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.sub_const c
    exact hc.gradient
  have h := b.green_compact e hf (hg.sub (contDiff_const (c := c))) hz
  change (∫ x, b.positionL e f x * (g x - c) ∂law volume b.U) =
      ∫ x, ⟪gradient f x,gradient (fun y => g y - c) x⟫ ∂law volume b.U at h
  simp_rw [he] at h
  exact h

end BPS.Blocks
