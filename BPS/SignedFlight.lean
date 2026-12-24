module

public import BPS.PhaseCoreCenter
public import BPS.BouncePair

/-! The streaming part of the generator after removing the symmetric bounce. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

@[expose] noncomputable def signedFlight (ψ : Phase E → ℝ) (z : Phase E) :=
  flightD ψ z + b.signed z / 2 * (ψ (b.turn z) - ψ z)

end BPS.Blocks
