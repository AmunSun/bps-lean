module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Fix both normalizations in (2.1). Mathlib uses diameter^k for covers,
so a k-dimensional Euclidean ball of diameter one supplies the coefficient. -/

public section
open MeasureTheory
namespace BPS

@[expose] noncomputable def diameterUnit (k : ℕ) :=
  volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (1/2))

@[expose] noncomputable def surface (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Measure E :=
  let k := Module.finrank ℝ E - 1
  diameterUnit k • Measure.hausdorffMeasure (k:ℝ)

theorem diameterUnit_pos (k : ℕ) : 0 < diameterUnit k :=
  Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr (by norm_num))

theorem diameterUnit_finite (k : ℕ) : diameterUnit k ≠ ⊤ :=
  measure_ball_lt_top.ne

end BPS
