module

public import BPS.UnitBochner

/-! Compact gradient bound for a C¹ strongly convex potential. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped ContDiff Topology
namespace BPS.SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f V : E → ℝ} {ι : Type*} [Fintype ι]
  (e : OrthonormalBasis ι ℝ E) (o : E)


theorem Test.unit_limit (hf : Test f) (hV : ContDiff ℝ 1 V) (hc : ConvexOn ℝ univ V) :
    (∫ x, gradSq e f x * weight (V+q1 o) x) ≤
      ∫ x, weightedLap e (V+q1 o) f x ^ 2 * weight (V+q1 o) x := by
  let r := fun n : ℕ => 1 / ((n : ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  let κ : ℕ → ContDiffBump (0 : E) :=
    fun n => ⟨r n / 2,r n,half_pos (hr n),half_lt_self (hr n)⟩
  have ht : Tendsto (fun i => (κ i).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (i) := (hf.partial (e i)).smooth.continuous
  have hd (i j) := ((hf.partial (e j)).partial (e i)).smooth.continuous

  have hq := q1_smooth o
  have hq' := hq.continuous_fderiv (by simp)
  have h₁ := local_formula_limit ht hV (fun x r _ => gradSq e f x * exp (-(r+q1 o x)))
    (by have := hq.continuous; unfold gradSq; fun_prop) hf.compact.isCompact (by
      intro x hx r _
      have hz (i) := (zero_part hx (e i) (e i)).1
      simp [gradSq,hz])
  have h₂ := local_formula_limit ht hV
    (fun x r A => (∑ i, (part (e i) f x * ((A + fderiv ℝ (q1 o) x) (e i)) -
      part (e i) (part (e i) f) x))^2 * exp (-(r+q1 o x)))
    (by have := hq.continuous; fun_prop) hf.compact.isCompact (by
      intro x hx r _
      have hz (i) := zero_part hx (e i) (e i)
      simp [fun i => (hz i).1,fun i => (hz i).2])

  have hl (W : E → ℝ) (hw : ContDiff ℝ 1 W) (x : E) :
      weightedLap e (W+q1 o) f x =
      ∑ i, (part (e i) f x * ((fderiv ℝ W x + fderiv ℝ (q1 o) x) (e i)) -
        part (e i) (part (e i) f) x) := by
    simp only [weightedLap,adj,part,fderiv_add (hw.differentiable one_ne_zero x)
      (hq.differentiable (by simp) x)]
  simp_rw [hl V hV]
  refine le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun n => ?_)
  have hh := moll_smooth (κ n) hV.continuous
  have hi := hf.unit_smooth e o hh (moll_convex (κ n) hV.continuous hc)
  simp_rw [hl _ (hh.of_le (by simp))] at hi
  exact hi

end BPS.SecondOrder
