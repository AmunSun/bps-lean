module

public import BPS.PerimeterWall
public import BPS.PerimeterSplit

/-! Control each finite logarithmic secant by a small-time wall estimate. -/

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

omit [CompleteSpace D] in
theorem wall_secant {c : E} {r H M R t : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hball : ∀ w, ‖w-c‖ ≤ r → w ∈ b.S ∧ b.h w ≤ H)
    (hmin : ∀ y ∈ b.S, M ≤ b.base y + b.h y)
    (hz : 0 < ∫ x, b.A x 0) (ht : 0 < t)
    (hsl : Integrable b.slopeDensity)
    (hi : ∀ s, 0 ≤ s → Integrable (fun x => b.A x s))
    (hS : (interior b.S).Nonempty) {p : ℝ}
    (hW : b.cheap (frontier (closure b.S) ∩ Metric.closedBall c R) p) :
    (∫ x, b.A x 0) * ((log (∫ x, b.A x t) - log (∫ x, b.A x 0))/t) ≤
      ((b.scale/r) * (Module.finrank ℝ E + 1 + (b.base c+H-M))) *
      (∫ x, tail c R x * b.A x 0) + b.scale * (∫ x, b.slopeDensity x) + p := by
  let C := (b.scale/r) * (Module.finrank ℝ E + 1 + (b.base c+H-M))
  let Z := ∫ x, tail c R x * b.A x 0
  let S := ∫ x, b.slopeDensity x
  have hz' : 0 ≤ Z := integral_nonneg (fun x =>
    mul_nonneg (tail_nonneg hR c x) (b.nonneg x _ le_rfl))
  have hpos (s : ℝ) (hu : 0 ≤ s) : 0 < ∫ x, b.A x s :=
    hz.trans_le (integral_mono (hi 0 le_rfl) (hi s hu)
      (fun x => b.grows x (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu))
  have hc := b.concave (PL.integral (μ := volume)) hz hi
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨U,ho,hU,hgU⟩ := hW ε hε
  have hd : Disjoint (Metric.closedBall c R \ U) (frontier (closure b.S)) :=
    disjoint_left.mpr fun _ hx hy => hx.2 (hU ⟨hy,hx.1⟩)
  obtain ⟨L,hL⟩ := b.away ((isCompact_closedBall c R).diff ho) hS hd
  have hlim : Tendsto (fun s => C * exp (s*C) * Z + b.scale * exp (L*b.scale*s) * S)
      (𝓝[>] 0) (𝓝 (C*Z + b.scale*S)) := by
    simpa using (show Continuous (fun s => C * exp (s*C) * Z +
      b.scale * exp (L*b.scale*s) * S) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  rw [add_assoc (_+_) p ε]
  apply ge_of_tendsto (hlim.add_const (p+ε))
  filter_upwards [Ioc_mem_nhdsGT ht,hL,hgU] with s hs hl hw
  have hu := b.split_wall (c := c) (L := L) hR hs.1 hsl hi ho
    (hl.mono fun _ hx h1 h2 => hx ⟨Metric.ball_subset_closedBall h1,h2⟩)
  have hg := b.tail_growth hr hR hball hmin hz hs.1 (hi s hs.1.le)
  have hg' : (∫ x, tail c R x * b.A x s) - Z ≤ s * (C * exp (s*C)) * Z := by
    refine (sub_le_sub hg (le_refl Z)).trans ?_
    rw [← sub_one_mul]
    exact mul_le_mul_of_nonneg_right exp_tail hz'
  apply le_of_mul_le_mul_left _ hs.1
  refine (secant (F := fun s => ∫ x, b.A x s) hpos hc hs.1 hs.2).trans (hu.trans ?_)
  exact (add_le_add (add_le_add_left hg' _) hw).trans (le_of_eq (by unfold S Z; ring))

end BPS.Blocks
