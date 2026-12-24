module

public import BPS.BochnerLimit

/-! The weighted Hessian estimate for the actual proposal on compact tests. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}


open SecondOrder Weighted
variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)

omit [MeasurableSpace E] [BorelSpace E] in
theorem potential_c1 : ContDiff ℝ 1 b.V := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨fun x => innerSL ℝ (b.G x), (innerSL ℝ).continuous.comp b.continuous_G,
    fun x => (b.smooth.1 x).hasFDerivAt⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem position_operator (f : E → ℝ) (x : E) :
    weightedLap e b.V f x = part (b.G x) f x - lap e f x := by
  have hd (i) : part (e i) b.V x = ⟪e i,b.G x⟫ := by
    rw [part,(b.smooth.1 x).hasFDerivAt.fderiv,real_inner_comm]
    rfl
  unfold weightedLap adj
  simp_rw [hd]
  rw [Finset.sum_sub_distrib,lap]
  congr 1
  have he := congrArg (fderiv ℝ f x) (e.sum_repr' (b.G x))
  simp only [map_sum,map_smul,smul_eq_mul] at he
  simpa only [part,mul_comm] using he

/-- The estimate uses the normalized position law and the same b.G as
the simulator. No differentiability of b.G is imposed. -/
theorem compact_bochner (hz : 0 < ∫ x, b.U x) {f : E → ℝ} (hf : SecondOrder.Test f) :
    (∫ x, hessSq e f x ∂law volume b.U) ≤
      ∫ x, (part (b.G x) f x - lap e f x)^2 ∂law volume b.U := by
  have hc : ConvexOn ℝ univ b.V := by simpa using (b.model 0).convex
  have hi (w : E → ℝ) : (∫ x, w x ∂law volume b.U) =
      (∫ x, w x * weight b.V x) / ∫ x, b.U x := by
    have h := weighted_event b.measurable (fun x => (exp_pos _).le) hz MeasurableSet.univ w
    rw [setIntegral_univ,setIntegral_univ] at h
    simp_rw [mul_comm (b.U _) _] at h
    exact h
  rw [hi,hi]
  simp_rw [← b.position_operator e]
  exact div_le_div_of_nonneg_right (hf.convex_bound b.potential_c1 hc e) hz.le

end BPS.Blocks
