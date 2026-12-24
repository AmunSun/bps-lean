module

public import BPS.Generator
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth phase cutoffs commute with reflection. Simultaneously scaling
both coordinates gives a uniform bound for the transport derivative. -/

public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

@[expose] noncomputable def phaseProfile : ContDiffBump (0:ℝ) :=
  ⟨1,2,one_pos,one_lt_two⟩

@[expose] noncomputable def phaseMask (z : Phase E) : ℝ :=
  phaseProfile (‖z.1‖^2 + ‖z.2‖^2)

@[expose] noncomputable def phaseScale (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

@[expose] noncomputable def phaseCut (n : ℕ) (z : Phase E) : ℝ :=
  phaseMask (phaseScale n • z)

section
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem phaseMask_smooth : ContDiff ℝ ∞ (phaseMask (E := E)) := by
  apply phaseProfile.contDiff.comp
  simp only [← real_inner_self_eq_norm_sq]
  exact (contDiff_fst.inner ℝ contDiff_fst).add (contDiff_snd.inner ℝ contDiff_snd)

theorem phaseScale_pos (n : ℕ) : 0 < phaseScale n := by
  unfold phaseScale
  positivity

theorem phaseCut_smooth (n : ℕ) : ContDiff ℝ ∞ (phaseCut (E := E) n) := by
  exact phaseMask_smooth.comp (show ContDiff ℝ ∞ (fun z : Phase E => phaseScale n • z) by fun_prop)

theorem phaseCut_le (n : ℕ) (z : Phase E) : ‖phaseCut n z‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ phaseCut n z from phaseProfile.nonneg)]
  exact phaseProfile.le_one

omit [InnerProductSpace ℝ E] in
theorem phaseMask_zero {z : Phase E} (h : 2 ≤ ‖z‖) : phaseMask z = 0 := by
  apply phaseProfile.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change (2:ℝ) ≤ _
  rw [Prod.norm_def,le_max_iff] at h
  rcases h with h|h <;> nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]

theorem phaseCut_flight (n : ℕ) (z : Phase E) :
    flightD (phaseCut n) z = flightD phaseMask (phaseScale n • z) := by
  let A : Phase E →L[ℝ] Phase E := phaseScale n • ContinuousLinearMap.id ℝ _
  have he : phaseCut n = phaseMask ∘ A := rfl
  have hd := (phaseMask_smooth.differentiable (by simp) (A z)).hasFDerivAt.comp z
    A.hasFDerivAt
  rw [he,flightD,hd.fderiv,flightD]
  change fderiv ℝ phaseMask (A z) (phaseScale n • z.2,phaseScale n • (0:E)) = _
  rw [smul_zero]
  rfl

theorem phaseCut_limit (z : Phase E) :
    Tendsto (fun n => phaseCut n z) atTop (𝓝 1) ∧
    Tendsto (fun n => flightD (phaseCut n) z) atTop (𝓝 0) := by
  have hu : Tendsto phaseScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun n => phaseScale n • z) atTop (𝓝 0) := by
    simpa using hu.smul_const z
  have hd : Continuous (flightD (E := E) phaseMask) :=
    (phaseMask_smooth.continuous_fderiv (by simp)).clm_apply (continuous_snd.prodMk continuous_const)
  have he : phaseMask (0 : Phase E) = 1 := by
    apply phaseProfile.one_of_mem_closedBall
    simp [Metric.mem_closedBall,phaseProfile]
  have hg : flightD phaseMask (0 : Phase E) = 0 := by
    change fderiv ℝ phaseMask (0 : Phase E) 0 = 0
    exact map_zero _
  constructor
  · rw [← he]
    exact (phaseMask_smooth.continuous.tendsto _).comp hv
  simp_rw [phaseCut_flight]
  exact hg ▸ (hd.tendsto _).comp hv

end

omit [MeasurableSpace E] [BorelSpace E] in
theorem phaseCut_turn (n : ℕ) (z : Phase E) :
    phaseCut n (b.turn z) = phaseCut n z := by
  simp only [phaseCut,phaseMask,turn,Prod.smul_fst,Prod.smul_snd,norm_smul,Geometry.speed]

omit [MeasurableSpace E] [BorelSpace E] in
theorem phaseCut_compact (n : ℕ) : HasCompactSupport (phaseCut (E := E) n) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Phase E) (2 / phaseScale n))
  intro z hz
  by_contra h
  rw [Metric.mem_closedBall,dist_zero_right] at h
  have hn := phaseScale_pos n
  apply hz
  apply phaseMask_zero
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hn,mul_comm]
  exact ((div_lt_iff₀ hn).mp (not_le.mp h)).le

omit [MeasurableSpace E] [BorelSpace E] in
theorem phaseCut_uniform : ∃ C : ℝ, ∀ n : ℕ, ∀ z : Phase E, ‖flightD (phaseCut n) z‖ ≤ C := by
  have hk : HasCompactSupport (phaseMask (E := E)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phase E) 2)
    intro z hz
    by_contra h
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact hz (phaseMask_zero (not_le.mp h).le)
  have hd : Continuous (flightD (E := E) phaseMask) :=
    (phaseMask_smooth.continuous_fderiv (by simp)).clm_apply (continuous_snd.prodMk continuous_const)
  obtain ⟨C,hC⟩ := (flightD_support hk).exists_bound_of_continuous hd
  exact ⟨C,fun n z => by rw [phaseCut_flight]; exact hC _⟩

end BPS.Blocks
