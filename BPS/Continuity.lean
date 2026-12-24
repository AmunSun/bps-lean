module

public import BPS.PhaseFlow
public import BPS.Strong

/-! Right continuity at the origin for the actual simulation tape. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Flow Weighted Filter
open scoped Topology

variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] (c : b.Initial ρ γ)

theorem Initial.free_read (w : Tape E) (t : ℝ)
    (hr : max t 0 ≤ (w.2 0).1.1)
    (hc : max t 0 ≤ b.proposalTime w.1.1 w.1.2 (max t 0) (w.2 0).1.2) :
    c.read t w = fly (max t 0) w.1 := by
  classical
  let u := max t 0
  let p := b.simulate ρ (stdGaussian E) c.positive (le_max_right t 0)
  have h0 : p.state 0 w = (w.1,u,0) := rfl
  have h1 : p.state 1 w = (fly u w.1,0,0) := by
    change b.stepState (w.1,u,0) (w.2 0) = _
    have hh := le_min hr hc
    change u ≤ min (w.2 0).1.1 (b.proposalTime w.1.1 w.1.2 u (w.2 0).1.2) at hh
    by_cases hz : u = 0
    · simp [stepState,hz,fly]
    simp only [stepState,hz,↓reduceIte,select,hh,fly]
  let i := Nat.find (p.exists_done w)
  have hd : (p.state 1 w).2.1 = 0 := by rw [h1]
  have hi : i ≤ 1 := Nat.find_min' (p.exists_done w) (fun _ => hd)
  have hz : (p.state i w).2.1 = 0 := Nat.find_spec (p.exists_done w) ⟨1,hd⟩
  change (p.state i w).1 = fly u w.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with he|he
  · rw [he,h0] at hz
    change u = 0 at hz
    rw [he,h0,hz]
    simp [fly]
  rw [he,h1]

omit [CompleteSpace D] [IsProbabilityMeasure ρ] in
theorem Initial.first_clocks :
    ∀ᵐ w ∂b.PacketLaw c.positive, 0 < (w.2 0).1.1 ∧ 0 < (w.2 0).1.2 := by
  have := c.probability
  have ha := isProbabilityMeasure_expMeasure c.positive
  have hb := isProbabilityMeasure_expMeasure (zero_lt_one : (0:ℝ) < 1)
  have hd : ∀ᵐ r ∂draws (stdGaussian E) γ, 0 < r.1.1 ∧ 0 < r.1.2 := by
    unfold draws
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun r : ℝ × ℝ => 0 < r.1 ∧ 0 < r.2) ?_
    exact (Measure.quasiMeasurePreserving_fst.ae
      (Race.refresh c.positive (le_refl (0:ℝ))).positive).and
      (Measure.quasiMeasurePreserving_snd.ae
        (Race.refresh one_pos (le_refl (0:ℝ))).positive)
  rw [← tape_law (stdGaussian E) c.positive 0] at hd
  exact Measure.quasiMeasurePreserving_snd.ae
    (ae_of_ae_map (measurable_pi_apply 0).aemeasurable hd)

theorem Initial.read_limit :
    ∀ᵐ w ∂b.PacketLaw c.positive, Tendsto (fun t => c.read t w) (𝓝 0) (𝓝 w.1) := by
  filter_upwards [c.first_clocks] with w hw
  have ht : Tendsto (fun t : ℝ => max t 0) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.max (continuous_const (y := (0:ℝ)))).tendsto 0
  have hf : Tendsto (fun t : ℝ => fly (max t 0) w.1) (𝓝 0) (𝓝 w.1) := by
    have hc : Continuous (fun t : ℝ => fly (max t 0) w.1) := by unfold fly; fun_prop
    simpa [fly] using hc.tendsto 0
  apply hf.congr'
  have he : ∀ᶠ t in 𝓝 (0:ℝ), max t 0 ≤ b.proposalTime w.1.1 w.1.2 (max t 0) (w.2 0).1.2 := by
    unfold proposalTime Race.proposed
    by_cases hp : 0 < b.β*‖w.1.2‖^2
    · simp only [hp,↓reduceIte]
      exact (ht.eventually (gt_mem_nhds (Clock.inverse hp hw.2 (s := ⟪w.1.2,b.G w.1.1⟫)).1)).mono
        fun _ hu => le_of_lt hu
    simp [hp]
  filter_upwards [ht.eventually (gt_mem_nhds hw.1),he] with t hr hc
  exact (c.free_read w t (le_of_lt hr) hc).symm

theorem Initial.strong_zero (g : Space b.phaseLaw) :
    Tendsto (fun t => c.evolve t g) (𝓝 0) (𝓝 g) := by
  have := c.probability
  exact push_limit c.read_map (b.start_map c.positive) c.read_limit g

end BPS.Blocks
