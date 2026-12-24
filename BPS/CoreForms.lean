module

public import BPS.PhaseMacro
public import BPS.FormDerivatives

/-! The three parity identities on the smooth adjoint graph. -/

public section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

open Flow Weighted SecondOrder
variable [IsProbabilityMeasure (law volume b.U)]

/-- The two pairings involving the Poisson velocity determine the
remaining mixed derivative. Its macroscopic and refresh contributions
follow from the weak graph equations. -/
theorem core_forms {a γ : ℝ} (ha : 0 < a)
    (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (ho : b.PhaseWeak γ b.phaseOne 0) {g G S B C R : b.VelL}
    (hw : b.PhaseWeak γ g (√a • G)) {φ : Phase E → ℝ}
    (hf : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (he : ⇑g =ᵐ[b.phaseLaw] φ) (hs : ⇑S =ᵐ[b.phaseLaw] b.bouncePart a φ)
    (hB : ⇑B =ᵐ[b.phaseLaw] b.jumpTest a φ)
    (hcross : ⟪S,b.poisson a (push b.position_map g)⟫ = -⟪B,C⟫)
    (hR : ⟪G,b.poisson a (push b.position_map g)⟫ =
      ⟪(2:ℝ)⁻¹ • (g + lift b.velocity_map g) - b.phasePi g,R⟫ - ‖push b.position_map g‖^2 -
      (γ/√a)*⟪g,b.poisson a (push b.position_map g)⟫ +
      ⟪S,b.poisson a (push b.position_map g)⟫) :
    Parity.Forms (b.coreState a g R B C) (γ / √a) (fderiv ℝ b.normForm g G)
      (fderiv ℝ (b.mixForm a) g G) (fderiv ℝ (b.gradForm a) g G) := by
  have hm := b.macro ha hpi hz hw hk he hs
  let o := (2:ℝ)⁻¹ • (g - lift b.velocity_map g)
  let p := push b.position_map g
  have hp := b.poisson_odd ha hpi hz p
  refine ⟨b.core_norm ha ho hw hf hk he hB,?_,?_⟩
  · change fderiv ℝ (b.mixForm a) g G = -‖p‖^2 +
      ⟪(2:ℝ)⁻¹ • (g + lift b.velocity_map g) - b.phasePi g,R⟫ +
      ⟪b.gradProj o,o⟫ - γ/√a * ⟪b.poisson a p,o⟫ - ⟪B,C⟫
    have hg : ⟪b.poisson a p,o⟫ = ⟪g,b.poisson a p⟫ :=
      (b.odd_pair hp g).trans (real_inner_comm _ _)
    rw [b.mixForm_inner,hm,b.odd_pair hp G,real_inner_comm G (b.poisson a p),hR,hcross,hg]
    unfold o p
    ring
  change fderiv ℝ (b.gradForm a) g G = ⟪b.poisson a p,o⟫
  rw [b.gradForm_inner,hm,b.gradProj_pair ha hpi hz]

end BPS.Blocks
