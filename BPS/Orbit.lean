module

public import BPS.Elliptic

/-! Parity energy of the simulated law in dimensionless time. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Flow Weighted Parity

variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] (c : b.Initial ρ γ)

@[expose] noncomputable def Initial.trace (c : b.Initial ρ γ) (a t : ℝ) : Parity.Trace b.VelL :=
  let _ := c.probability
  let u := t / √a
  let ψ := c.psi u
  let ψ' := lift b.velocity_map ψ
  let f := c.avg u
  ⟨‖f‖,(2:ℝ)⁻¹ • (ψ + ψ') - lift b.position_map f,
    (2:ℝ)⁻¹ • (ψ - ψ'),b.poisson a f⟩

theorem Initial.at_origin (a : ℝ) :
    (c.trace a 0).even = 0 ∧ (c.trace a 0).odd = 0 ∧
    (c.trace a 0).z^2 = (∫ x, (ρ.rnDeriv (law volume b.U) x).toReal ∂ρ) - 1 := by
  simp only [Initial.trace,zero_div,c.flip_start,c.start_norm,sub_self,smul_zero,and_true]
  rw [c.avg_zero,Initial.psi,c.evolve_zero,← two_smul ℝ,inv_smul_smul₀ (by norm_num),sub_self]

theorem Initial.trace_gap {a : ℝ} (ha : 0 < a) (hpi : b.Poincare volume a) (t : ℝ) :
    ‖(c.trace a t).w‖ ≤ (c.trace a t).z := by
  have := c.probability
  exact b.poisson_gap ha hpi c.mass _

/-- The remaining dynamics question. Both limits in Approximation now
refer to the energy of the concrete tape density in phase L². -/
@[expose] def Initial.domain (c : b.Initial ρ γ) (d a M ε : ℝ) : Prop :=
  Nonempty (Approximation b.VelL d (Reading.stop d M ε) (c.trace a))

theorem Initial.analysis {a d M ε : ℝ} (ha : 0 < a) (hpi : b.Poincare volume a)
    (hd : c.domain d a M ε) :
    Reading.Analysis (c.trace a) ρ (law volume b.U)
      ((tape ρ (stdGaussian E) c.positive).map (Prod.fst ∘ c.read (duration d a M ε))) d M ε := by
  obtain ⟨he,ho,hs⟩ := c.at_origin a
  exact ⟨fun t _ => c.trace_gap ha hpi t,he,ho,hs,hd,c.avg_norm (duration d a M ε)⟩

end BPS.Blocks
