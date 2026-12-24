module

public import BPS.PositionError

/-! Coupled cutoffs and compact averaging kernels in position space. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open SecondOrder Weighted Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology
variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {k f : E → ℝ}


theorem local_kernel {χ : E → ℝ} (hc : SecondOrder.Test χ) {δ : ℝ} (hd : 0 < δ) :
    ∃ ρ : ContDiffBump (0:E), ρ.rOut ≤ δ ∧ ρ.rOut ≤ 2*ρ.rIn ∧
      ∀ x ∈ tsupport χ, ∀ y, ρ.normed volume (x-y) ≠ 0 →
        dist x y ≤ δ ∧ b.V x ≤ b.V y + 1 := by
  have hm := hc.compact.isCompact.uniformContinuousAt_of_continuousAt b.V
    (fun _ _ => b.potential_c1.continuous.continuousAt) (Metric.dist_mem_uniformity one_pos)
  obtain ⟨r,hr,hs⟩ := Metric.uniformity_basis_dist.mem_iff.mp hm
  let t := min r δ
  have ht := lt_min hr hd
  let ρ : ContDiffBump (0:E) := ⟨t/2,t,half_pos ht,half_lt_self ht⟩
  refine ⟨ρ,min_le_right _ _,show t ≤ 2*(t/2) by linarith,?_⟩
  intro x hx y hy
  have hd' : dist x y < t := by
    have ha : x-y ∈ Function.support (ρ.normed volume) := hy
    rw [ρ.support_normed_eq,Metric.mem_ball,dist_zero_right] at ha
    rwa [dist_eq_norm]
  have ha : dist (b.V x) (b.V y) < 1 :=
    hs (a := (x,y)) (hd'.trans_le (min_le_left _ _)) hx
  exact ⟨hd'.le.trans (min_le_right _ _),by linarith [(abs_lt.mp (by rwa [Real.dist_eq] at ha :
    |b.V x-b.V y| < 1)).2]⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem position_cuts :
    ∃ (C : ℝ) (χ : ℕ → E → ℝ), (∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) ∧
      ∀ n, SecondOrder.Test (χ n) ∧ (∀ x, |χ n x| ≤ 1) ∧
        ∀ v : E, ‖v‖ = 1 → ∀ x, |part v (χ n) x| ≤ C*(1/((n:ℝ)+1)) := by
  let η : ContDiffBump (0:E) := ⟨1,2,one_pos,one_lt_two⟩
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have hδ (n) : 0 < δ n := by unfold δ; positivity
  let A := fun n => δ n • ContinuousLinearMap.id ℝ E
  have hu : ContDiff ℝ ∞ (⇑η) := η.contDiff
  obtain ⟨C,hC⟩ := (η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hu.continuous_fderiv (by simp))
  refine ⟨C,fun n => η ∘ A n,?_,?_⟩
  · intro x
    have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hv : Tendsto (fun n => A n x) atTop (𝓝 0) := by simpa [A] using ht.smul_const x
    have he : η 0 = 1 := η.one_of_mem_closedBall (by simp [Metric.mem_closedBall,η])
    rw [← he]
    exact (η.continuous.tendsto 0).comp hv
  intro n
  refine ⟨⟨hu.comp (A n).contDiff,?_⟩,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (2/δ n))
    intro x hx
    by_contra h
    rw [Metric.mem_closedBall,dist_zero_right] at h
    apply hx
    apply η.zero_of_le_dist
    change _ ≤ dist (δ n • x) 0
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (hδ n),mul_comm]
    exact ((div_lt_iff₀ (hδ n)).mp (not_le.mp h)).le
  · intro x
    change |η (A n x)| ≤ 1
    rw [abs_of_nonneg η.nonneg]
    exact η.le_one
  intro v hv x
  rw [part,((hu.differentiable (by simp) (A n x)).hasFDerivAt.comp x (A n).hasFDerivAt).fderiv,
    comp_apply,← Real.norm_eq_abs]
  refine (le_of_opNorm_le _ (hC _) _).trans_eq ?_
  change C * ‖δ n • v‖ = C * δ n
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hδ n),hv,mul_one]

end BPS.Blocks
