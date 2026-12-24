module

public import BPS.UnitLimit

/-! The strong convexity estimate for the block generator. -/
@[expose] public section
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

variable [IsProbabilityMeasure (law volume b.U)] {a : ℝ}


omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure (law volume b.U)] in
theorem subtract_quadratic (ha : b.α = 1) :
    ConvexOn ℝ univ (fun x => b.V x - q1 b.o x) := by
  have h₁ := (b.first.model.pull (sq_nonneg _) b.K).convex
  have h₂ := b.residual.model.convex
  have h : (fun x => b.V x - q1 b.o x) =
      (fun x => Moreau.value b.f b.p (b.L^2) (b.K x)) +
      Moreau.value b.h b.prox b.B := by
    funext x
    simp [V,q1,Moreau.quad,ha]
    ring
  rw [h]
  exact h₁.add h₂

omit [IsProbabilityMeasure (law volume b.U)] in
theorem strong_compact (ha : b.α = 1) (hz : 0 < ∫ x, b.U x) (hf : SecondOrder.Test f) :
    (∫ x, ‖gradient f x‖^2 ∂law volume b.U) ≤
      ∫ x, (b.positionL e f x)^2 ∂law volume b.U := by
  have h := hf.unit_limit e b.o
    (b.potential_c1.sub ((q1_smooth b.o).of_le (by simp))) (b.subtract_quadratic ha)
  rw [show (fun x => b.V x-q1 b.o x) + q1 b.o = b.V by funext; simp] at h
  have he (x) : gradSq e f x = ‖gradient f x‖^2 := by
    rw [← e.sum_sq_norm_inner_right]
    simp only [gradSq,part,Real.norm_eq_abs,sq_abs,real_inner_comm (gradient f _) (e _),inner_gradient_left]

  simp_rw [he,b.position_operator] at h
  have hi (w : E → ℝ) : (∫ x, w x ∂law volume b.U) =
      (∫ x, w x * weight b.V x) / ∫ x, b.U x := by
    have hh := weighted_event b.measurable (fun x => (exp_pos _).le) hz MeasurableSet.univ w
    rw [setIntegral_univ,setIntegral_univ] at hh
    simp_rw [mul_comm (b.U _) _] at hh
    exact hh
  rw [hi,hi]
  exact div_le_div_of_nonneg_right h hz.le

theorem local_test (hf : SecondOrder.Test f) :
    MemLp (fun x => f x * exp (b.V x)) 2 (law volume b.U) := by
  have hc := hf.smooth.continuous.mul (Real.continuous_exp.comp b.potential_c1.continuous)
  have hk : HasCompactSupport (fun x => f x * exp (b.V x)) := hf.compact.mul_right
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  exact MemLp.of_bound hc.aestronglyMeasurable C (ae_of_all _ hC)


omit [IsProbabilityMeasure (law volume b.U)] in
theorem local_pair (hz : 0 < ∫ x, b.U x) (g : E → ℝ) {p q : b.PosL}
    (hp : ⇑p =ᵐ[law volume b.U] f)
    (hq : ⇑q =ᵐ[law volume b.U] fun x => g x * exp (b.V x)) :
    ⟪p,q⟫ = (∫ x, f x * g x) / (∫ x, b.U x) := by
  rw [b.pos_inner hp hq]
  have he := weighted_event b.measurable (fun _ => (exp_pos _).le) hz MeasurableSet.univ
    (fun x => f x * (g x * exp (b.V x)))
  rw [setIntegral_univ,setIntegral_univ] at he
  refine he.trans ?_
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only [U]
  rw [exp_neg]
  field_simp

theorem derivative_le (ha : b.α = 1) (hz : 0 < ∫ x, b.U x) (hf : SecondOrder.Test f)
    {l : b.PosL} (hl : ⇑l =ᵐ[law volume b.U] b.positionL e f) (v : E) :
    ‖(b.pos_test_mem (hf.partial v)).toLp _‖ ≤ ‖v‖ * ‖l‖ := by
  have hj := b.compact_veloc_mem hf hz
  have he : ⇑(hj.toLp _) =ᵐ[b.phaseLaw] fun z => ⟪gradient f z.1,z.2⟫ :=
    hj.coeFn_toLp.trans (ae_of_all _ fun z => by simp only [inner_gradient_left]; rfl)
  have hi := (b.vel_identity he).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,(b.pos_identity (b.pos_test_mem (hf.partial v)).coeFn_toLp).2,(b.pos_identity hl).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.strong_compact e ha hz hf) (sq_nonneg _))
  rw [← integral_const_mul]
  apply integral_mono (b.pos_test_mem (hf.partial v)).integrable_sq (hi.const_mul _)
  intro x
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (gradient f x) v) 2
  rw [sq_abs,mul_pow,inner_gradient_left,mul_comm] at h
  exact h

end BPS.Blocks
