module

public import BPS.PoissonSequence
public import BPS.SignedFlight

/-! Identify the antisymmetric flight applied to a velocity gradient. -/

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

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem flight_vel (hf : SecondOrder.Test f) (x v : E) :
    flightD (veloc f) (x,v) = part v (part v f) x := by
  have hd := ((hf.smooth.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) x).hasFDerivAt
  have ht := (hd.comp (x,v) (hasFDerivAt_fst (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_snd (𝕜 := ℝ))
  unfold flightD veloc part
  erw [ht.fderiv,(hd.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem part_basis (f : E → ℝ) (x v : E) :
    part v f x = ∑ i, part (e i) f x * ⟪e i,v⟫ := by
  conv_lhs => rw [← e.sum_repr v]
  simp only [part,map_sum,map_smul,smul_eq_mul,OrthonormalBasis.repr_apply_apply,mul_comm]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem hess_basis (hf : SecondOrder.Test f) (x v : E) :
    flightD (veloc f) (x,v) =
      ∑ i, ∑ j, part (e i) (part (e j) f) x * (⟪e i,v⟫ * ⟪e j,v⟫) := by
  rw [flight_vel hf,part_basis e (part v f)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf.commute (e i) v,part_basis e (part (e i) f),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [hf.commute (e j) (e i)]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem signed_vel (f : E → ℝ) (x v : E) :
    b.signedFlight (veloc f) (x,v) = flightD (veloc f) (x,v) -
      part (b.G x) f x * ⟪‖b.G x‖⁻¹ • b.G x,v⟫^2 := by
  rw [signedFlight]
  simp only [signed,veloc,turn,Geometry.reflect,part,map_sub,map_smul,smul_eq_mul,
    real_inner_smul_left,real_inner_comm v (b.G x),div_eq_mul_inv]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem transport_trace (f : E → ℝ) (x : E) :
    (∑ i, b.transportMatrix e f x i i) = -b.positionL e f x := by
  simp only [transportMatrix,Finset.sum_sub_distrib,← Finset.mul_sum,← sq,positionL,lap]
  rcases b.normal_coord e x with h|h
  · rw [h]; ring
  have hn : ⟪‖b.G x‖⁻¹ • b.G x,‖b.G x‖⁻¹ • b.G x⟫ = 0 := by
    rw [← e.sum_inner_mul_inner]
    simp only [show ∀ i, ⟪e i,‖b.G x‖⁻¹ • b.G x⟫ = 0 from fun i => congrFun h i,
      mul_zero,Finset.sum_const_zero]
  have hx : b.G x = 0 := by simpa using (inner_self_eq_zero.mp hn)
  simp [hx,part]

omit [MeasurableSpace E] [BorelSpace E] in
theorem transport_expansion (hf : SecondOrder.Test f) (x v : E) :
    b.signedFlight (veloc f) (x,v) =
      ∑ i, ∑ j, b.transportMatrix e f x i j * (⟪e i,v⟫ * ⟪e j,v⟫) := by
  rw [b.signed_vel,hess_basis e hf,← e.sum_inner_mul_inner (‖b.G x‖⁻¹ • b.G x) v,
    sq,Finset.sum_mul]
  simp only [transportMatrix,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [normalCoord,real_inner_comm (‖b.G x‖⁻¹ • b.G x)]
  ring

end BPS.Blocks
