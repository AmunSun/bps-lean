module

public import BPS.Proposal

/-! Integrability of the proposal implies attainment of its minimum. -/

public section
open MeasureTheory Real Set Metric Filter
open scoped Topology
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ E]
  [CompleteSpace D] [MeasurableSpace E] [BorelSpace E]
  (b : Blocks E D) {m : Measure E} [Measure.IsAddHaarMeasure m]

theorem bounded_level (hi : Integrable b.U m) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, b.V x ≤ b.V 0 + 1 → ‖x‖ ≤ R := by
  have hv : Continuous b.V :=
    continuous_iff_continuousAt.mpr (fun x => (b.smooth.1 x).continuousAt)
  have hc : ConvexOn ℝ univ b.V := by simpa using (b.model 0).convex
  let H := b.V 0+1
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (hv.continuousAt.eventually (gt_mem_nhds (show b.V 0 < H by unfold H; linarith)))
  let S := {y | exp (-H) ≤ b.U y}
  have hm : MeasurableSet S := measurableSet_le measurable_const b.measurable
  obtain ⟨K,_,hk,hsmall⟩ := hm.exists_isCompact_sdiff_lt
    (hi.measure_ge_lt_top (exp_pos _)).ne (measure_ball_pos m (0:E) (half_pos hr)).ne'
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall (0:E)
  refine ⟨max 1 (2*R+r),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x h
  by_contra! hx
  have hfar : 2*R+r < ‖x‖ := (le_max_right _ _).trans_lt hx
  have sub : ball ((1/2:ℝ) • x) (r/2) ⊆ S \ K := by
    intro y hy
    have hd : ‖y - (1/2:ℝ) • x‖ < r/2 := by simpa [dist_eq_norm] using hy
    constructor
    · let z := (2:ℝ) • (y - (1/2:ℝ) • x)
      have hz : b.V z < H := hball (show z ∈ ball (0:E) r by
        rw [mem_ball,dist_zero_right]
        unfold z
        rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith)
      have ht := hc.2 (mem_univ x) (mem_univ z)
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      rw [show (1/2:ℝ) • x + (1/2:ℝ) • z = y by unfold z; module,smul_eq_mul,smul_eq_mul] at ht
      change exp (-H) ≤ exp (-b.V y)
      rw [exp_le_exp]
      unfold H at *
      linarith
    · intro hy'
      have hyR : ‖y‖ ≤ R := by simpa using hR hy'
      have hh := norm_le_norm_add_norm_sub y ((1/2:ℝ) • x)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hh
      linarith
  have hle := measure_mono (μ := m) sub
  rw [Measure.addHaar_ball_center] at hle
  exact hsmall.not_ge hle

theorem minimum (hi : Integrable b.U m) : ∃ x, ∀ y, b.V x ≤ b.V y := by
  have hv : Continuous b.V :=
    continuous_iff_continuousAt.mpr (fun x => (b.smooth.1 x).continuousAt)
  obtain ⟨R,_,hR⟩ := b.bounded_level hi
  apply hv.exists_forall_le' 0
  filter_upwards [(isCompact_closedBall (0:E) R).compl_mem_cocompact] with x hx
  by_contra! h
  exact hx (by simpa using hR x (by linarith))

end BPS.Blocks
