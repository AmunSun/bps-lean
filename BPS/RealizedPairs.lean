module

public import BPS.SmoothForms
public import BPS.PhaseCoreClosure

/-! The concrete core pairs for the simulated time averages. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Weighted Flow Parity Filter
open scoped Topology

variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] {a d : ℝ}

/-- Realize the graph approximation on the actual, dimensionless clock.
The graph is obtained from the simulated process, not a second trajectory. -/
theorem Initial.realized_pairs (c : b.Initial ρ (Flight.refresh d a))
    (ha : 0 < a) (hpi : b.Poincare volume a)
    (hd : 1 ≤ d) (hdim : d = (Module.finrank ℝ E : ℝ)) : c.pairs a d := by
  have := c.probability
  intro δ hδ t ht
  obtain ⟨g,G,hw,hg,h₁,h₂⟩ := c.smooth_phase ha hδ ht
  choose R B C hR hC hf using fun i => b.smooth_forms ha hpi c.mass hd hdim c.weak_one (hw i) (hg i)
  exact ⟨⟨g,G,R,B,C,hR,hC,hf,h₁,h₂⟩⟩

end BPS.Blocks
