module

public import BPS.PoissonSequence

/-! Bochner's inequality with the unit quadratic retained through mollification. -/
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

noncomputable def q1 (o x : E) := ‖x-o‖^2/2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem q1_smooth : ContDiff ℝ ∞ (q1 o) := by
  unfold q1
  simp only [← real_inner_self_eq_norm_sq]
  have h : ContDiff ℝ ∞ (fun x : E => x-o) := contDiff_id.sub contDiff_const
  exact ((h.inner ℝ h).div_const 2)

omit [MeasurableSpace E] [BorelSpace E] in
theorem q1_part (v : E) (x : E) : part v (q1 o) x = ⟪v,x-o⟫ := by
  have h : HasGradientAt (q1 o) (x-o) x := by
    rw [show q1 o = Moreau.quad 1 o by funext; simp [q1,Moreau.quad]]
    simpa using (Moreau.quadratic 1 o zero_le_one).gradient x
  rw [part,h.hasFDerivAt.fderiv,real_inner_comm]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem add_q1 (hV : ContDiff ℝ ∞ V) (v w x : E) :
    part v (part w (V + q1 o)) x = part v (part w V) x + ⟪w,v⟫ := by
  have he : part w (V + q1 o) = fun y => part w V y + ⟪w,y-o⟫ := by
    funext y
    rw [part,fderiv_add (hV.differentiable (by simp) _)
      ((q1_smooth o).differentiable (by simp) _),← q1_part o w y]
    rfl
  have hl : HasFDerivAt (fun y => ⟪w,y-o⟫) (innerSL ℝ w) x := by
    simpa [Function.comp_def] using (innerSL ℝ w).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const o)
  erw [he,part,(((part_smooth hV w).differentiable (by simp) x).hasFDerivAt.add hl).fderiv]
  rfl

noncomputable def gradSq (e : ι → E) (f : E → ℝ) (x : E) :=
  ∑ i, (part (e i) f x)^2

omit [MeasurableSpace E] [BorelSpace E] in
theorem curvature_lower (hV : ContDiff ℝ ∞ V) (hc : ConvexOn ℝ univ V) (x : E) :
    gradSq e f x * weight (V+q1 o) x ≤ curvature e (V+q1 o) f x := by
  have hw : weight (V+q1 o) x = weight V x * weight (q1 o) x := by
    simp [weight,exp_add,mul_comm]
  have h := mul_nonneg (curvature_nonneg (f := f) hV hc e x)
    (show 0 ≤ weight (q1 o) x from (exp_pos _).le)
  refine (le_add_of_nonneg_right h).trans_eq ?_
  simp only [curvature,gradSq,hw,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [add_q1 o hV,mul_add,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_eq_single i]
  · simp [e.orthonormal.norm_eq_one]
    ring
  · intro j _ hj
    simp [e.orthonormal.2 hj]
  simp

theorem Test.unit_smooth (hf : Test f) (hV : ContDiff ℝ ∞ V) (hc : ConvexOn ℝ univ V) :
    (∫ x, gradSq e f x * weight (V+q1 o) x) ≤
      ∫ x, weightedLap e (V+q1 o) f x ^ 2 * weight (V+q1 o) x := by
  have hs : ContDiff ℝ ∞ (V+q1 o) := hV.add (q1_smooth o)
  rw [hf.bochner hs e]
  refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg (fun x =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (show 0 ≤ weight (V+q1 o) x from (exp_pos _).le))))
  apply integral_mono _ _ (curvature_lower e o hV hc)
  · simp only [gradSq,Finset.sum_mul,sq]
    exact integrable_finsetSum _ fun i _ =>
      (((hf.partial _).mul (hf.partial _).smooth).mul (weight_smooth hs)).int
  unfold curvature
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hf.partial _).mul (weight_smooth hs)).product
      ((hf.partial _).mul (part_smooth (part_smooth hs _) _))

end BPS.SecondOrder
