module

public import BPS.PerimeterSecant
public import BPS.PerimeterGauge

/-! Remove the artificial tail and cone slack in the wall estimate. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Perimeter Filter
open scoped Topology

/-- The assumptions on the nonsmooth block in the reading edition. The
two finite integrals are explicit because the real integral in Lean
defaults to zero on nonintegrable functions. -/
structure PerimeterData : Prop where
  epi : b.ClosedEpi
  positive : 0 < ∫ x, b.A x 0
  lower : ∃ M, ∀ y ∈ b.S, M ≤ b.base y + b.h y
  slope : Integrable b.slopeDensity
  boundary : IntegrableOn (fun x => b.A x 0) (frontier (closure b.S)) (surface E)
  bound : b.perimeter volume (surface E) ≤ b.P

omit [CompleteSpace D] in
theorem nonempty_inside (hz : 0 < ∫ x, b.A x 0) : (interior b.S).Nonempty := by
  obtain ⟨c,r,H,hr,hball⟩ := b.inner_ball hz
  exact ⟨c,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨r,hr,fun x hx => (hball x (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx).le)).1⟩)⟩

omit [CompleteSpace D] in
theorem secant_from_wall (h : b.PerimeterData)
    (hW : ∀ L : ℝ, 1 < L → ∀ K : Set E, IsCompact K →
      b.cheap (frontier (closure b.S) ∩ K) (b.scale*L*b.wall (surface E))) {t : ℝ} (ht : 0 < t) :
    (∫ x, b.A x 0) * ((log (∫ x, b.A x t) - log (∫ x, b.A x 0))/t) ≤
      b.scale * ((∫ x, b.slopeDensity x) + b.wall (surface E)) := by
  obtain ⟨M,hm⟩ := h.lower
  obtain ⟨c,r,H,hr,hball⟩ := b.inner_ball h.positive
  have hi := b.finite h.epi h.positive hm
  have hlim := (tail_vanish (hi 0 le_rfl) c).const_mul
    ((b.scale/r) * (Module.finrank ℝ E + 1 + (b.base c+H-M)))
  let S := ∫ x, b.slopeDensity x
  let W := b.wall (surface E)
  have hL : Tendsto (fun L => b.scale * S + b.scale*L*W) (𝓝[>] (1:ℝ))
      (𝓝 (b.scale * (S+W))) := by
    simpa only [mul_one,mul_add] using
      (show Continuous (fun L : ℝ => b.scale * S + b.scale*L*W) by fun_prop).continuousWithinAt
        (s := Ioi 1) (x := 1) |>.tendsto
  apply ge_of_tendsto hL
  filter_upwards [self_mem_nhdsWithin] with L hL
  have hu := (hlim.add_const (b.scale*S)).add_const (b.scale*L*W)
  rw [mul_zero,zero_add] at hu
  apply ge_of_tendsto hu
  exact Eventually.of_forall fun n => b.wall_secant hr (by positivity : 0 < (n:ℝ)+1)
    hball hm h.positive ht h.slope hi (b.nonempty_inside h.positive)
    (hW L hL _ (isCompact_closedBall _ _))

end BPS.Blocks
