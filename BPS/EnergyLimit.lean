module

public import BPS.Averages

/-! Construct the two endpoint limits required for domain approximation. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Flow Weighted Parity Filter
open scoped Topology

variable [IsProbabilityMeasure (law volume b.U)]

/-- Energy on an actual phase density, without a generator domain assumption. -/
@[expose] noncomputable def energyAt (a d : ℝ) (g : b.VelL) :=
  let f := push b.position_map g
  let r := lift b.velocity_map g
  Parity.energy (Parity.rate d)
    ⟨‖f‖,(2:ℝ)⁻¹ • (g+r) - lift b.position_map f,(2:ℝ)⁻¹ • (g-r),b.poisson a f⟩

omit [CompleteSpace D] in
theorem energy_cont (a d : ℝ) : Continuous (b.energyAt a d) := by
  unfold energyAt Parity.energy
  dsimp only
  fun_prop

variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] (c : b.Initial ρ γ)

@[expose] noncomputable def Initial.smoothedEnergy (c : b.Initial ρ γ) (d a δ t : ℝ) :=
  let _ := c.probability
  b.energyAt a d (c.evolve (t/√a) (c.mean δ (lift b.position_map c.base)))

omit [IsProbabilityMeasure (law volume b.U)] in
theorem Initial.energy_limit (d a t : ℝ) :
    Tendsto (fun δ => c.smoothedEnergy d a δ t) (𝓝 0)
      (𝓝 (Parity.energy (Parity.rate d) (c.trace a t))) := by
  have := c.probability
  have hu := c.mean_limit (lift b.position_map c.base)
  exact ((b.energy_cont a d).tendsto _).comp (((c.evolve (t/√a)).continuous.tendsto _).comp hu)

omit [IsProbabilityMeasure (law volume b.U)] in
theorem Initial.smoothed_zero (d a δ : ℝ) : ContinuousAt (c.smoothedEnergy d a δ) 0 := by
  have := c.probability
  let v := c.mean δ (lift b.position_map c.base)
  have ht : Tendsto (fun t : ℝ => t / √a) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const (√a)).tendsto (0:ℝ)
  change Tendsto (fun t => b.energyAt a d (c.evolve (t/√a) v)) (𝓝 0)
    (𝓝 (b.energyAt a d (c.evolve (0/√a) v)))
  rw [zero_div,c.evolve_zero]
  exact ((b.energy_cont a d).tendsto v).comp ((c.strong_zero v).comp ht)


omit [IsProbabilityMeasure (law volume b.U)] in
/-- It suffices to control the derivative forms on the specific averaged
starts. Endpoint energy limits and continuity at zero then follow. -/
theorem Initial.domain_of_averages {d a M ε : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ t : ℝ, 0 < t →
      ∃ D : ℝ, HasDerivAt (c.smoothedEnergy d a δ) D t ∧
        Nonempty (Graph b.VelL d (c.smoothedEnergy d a δ t) D)) :
    c.domain d a M ε := by
  classical
  let δ := fun i : ℕ => 1 / ((i : ℝ)+1)
  have hp (i) : 0 < δ i := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A := fun i t => c.smoothedEnergy d a (δ i) t
  refine ⟨⟨A,fun i => deriv (A i),?_,?_,?_,
    (c.energy_limit d a 0).comp ht,(c.energy_limit d a _).comp ht⟩⟩
  · intro i t ht'
    rcases (show 0 ≤ t from ht').eq_or_lt with rfl|hu
    · exact (c.smoothed_zero d a (δ i)).continuousWithinAt
    obtain ⟨_,hd,_⟩ := h _ (hp i) t hu
    exact hd.continuousAt.continuousWithinAt
  · intro i t hu
    obtain ⟨_,hd,_⟩ := h _ (hp i) t hu
    exact hd.deriv.symm ▸ hd
  · intro i t hu
    apply Classical.choice
    obtain ⟨_,hd,hg⟩ := h _ (hp i) t hu
    exact hd.deriv.symm ▸ hg

end BPS.Blocks
