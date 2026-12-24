module

public import BPS.PerimeterAway

/-! Split the increment in mass into the outer tail, the interior
slope and the increment on an open neighborhood of the boundary. -/

public section
open MeasureTheory Set Real Filter BPS.Perimeter

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

theorem split_wall {c : E} {s R L : ℝ} {U : Set E} (hR : 0 < R) (hs : 0 < s)
    (hsl : Integrable b.slopeDensity)
    (hi : ∀ t, 0 ≤ t → Integrable (fun x => b.A x t))
    (ho : IsOpen U)
    (hl : ∀ᵐ x, x ∈ Metric.ball c R → x ∉ U →
      b.A x s ≤ b.A x 0 + b.scale*s * exp (L*b.scale*s) * b.slopeDensity x) :
    (∫ x, b.A x s) - (∫ x, b.A x 0) ≤
      (∫ x, tail c R x * b.A x s) - (∫ x, tail c R x * b.A x 0) +
      b.scale*s * exp (L*b.scale*s) * (∫ x, b.slopeDensity x) +
      ((∫ x in U, b.A x s) - ∫ x in U, b.A x 0) := by
  have h0 := hi 0 le_rfl
  have h1 := hi s hs.le
  have g0 := tail_integrable h0 hR c
  have g1 := tail_integrable h1 hR c
  have hw := (h1.sub h0).indicator ho.measurableSet
  have hg := (g1.sub g0).add (hsl.const_mul (b.scale*s * exp (L*b.scale*s)))
  erw [← integral_sub h1 h0,← integral_sub g1 g0,← integral_const_mul,
    ← integral_add (g1.sub g0) (hsl.const_mul _),
    ← integral_sub h1.integrableOn h0.integrableOn,← integral_indicator ho.measurableSet,
    ← integral_add hg hw]
  refine integral_mono_ae (h1.sub h0) (hg.add hw) ?_
  filter_upwards [hl] with x hx
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [← mul_sub]
  have hm : b.A x 0 ≤ b.A x s := b.grows x le_rfl hs.le hs.le
  have ht := mul_nonneg (tail_nonneg hR c x) (sub_nonneg.mpr hm)
  have hp : 0 ≤ b.scale*s * exp (L*b.scale*s) * b.slopeDensity x := by
    have hs0 := b.nonneg x 0 le_rfl
    have hp := b.scales.1
    unfold slopeDensity
    positivity
  by_cases hu : x ∈ U
  · rw [indicator_of_mem hu]
    exact le_add_of_nonneg_left (add_nonneg ht hp)
  rw [indicator_of_notMem hu,add_zero]
  by_cases h : x ∈ Metric.ball c R
  · exact (sub_le_iff_le_add'.mpr (hx h hu)).trans (le_add_of_nonneg_left ht)
  have he : 1 ≤ ‖x-c‖ / R := by
    rw [one_le_div hR,← dist_eq_norm]
    exact le_of_not_gt h
  rw [tail,min_eq_left he,one_mul]
  exact le_add_of_nonneg_right hp

end BPS.Blocks
