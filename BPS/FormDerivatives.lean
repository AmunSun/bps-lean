module

public import BPS.GraphLimit

/-! Differentiate the two bounded Poisson terms of the parity functional. -/

public section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

open Flow Weighted
variable [IsProbabilityMeasure (law volume b.U)]

omit [CompleteSpace D] in
theorem mixForm_inner (a : ℝ) (g G : b.VelL) :
    fderiv ℝ (b.mixForm a) g G =
      ⟪b.poisson a (push b.position_map G),(2:ℝ)⁻¹ • (g - lift b.velocity_map g)⟫ +
      ⟪b.poisson a (push b.position_map g),(2:ℝ)⁻¹ • (G - lift b.velocity_map G)⟫ := by
  let P := (b.poisson a).comp (push b.position_map)
  let O : b.VelL →L[ℝ] b.VelL :=
    (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ - (lift b.velocity_map).toContinuousLinearMap)
  change fderiv ℝ (fun x => ⟪P x,O x⟫) g G = ⟪P G,O g⟫ + ⟪P g,O G⟫
  rw [((P.hasFDerivAt (x := g)).inner ℝ O.hasFDerivAt).fderiv,add_comm]
  rfl

omit [CompleteSpace D] in
theorem gradForm_inner (a : ℝ) (g G : b.VelL) :
    fderiv ℝ (b.gradForm a) g G =
      ⟪b.poisson a (push b.position_map g),b.poisson a (push b.position_map G)⟫ := by
  let P := (b.poisson a).comp (push b.position_map)
  have he : b.gradForm a = (2:ℝ)⁻¹ • (fun x => ‖P x‖^2) := by
    funext x
    change ‖P x‖^2 / 2 = (2:ℝ)⁻¹ * ‖P x‖^2
    ring
  rw [he,((P.hasFDerivAt (x := g)).norm_sq.const_smul ((2:ℝ)⁻¹)).fderiv]
  change ((2:ℝ)⁻¹ • (2 • (innerSL ℝ (P g)).comp P)) G = ⟪P g,P G⟫
  simp [two_smul]
  ring

end BPS.Blocks
