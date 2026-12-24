module

public import BPS.TransportBound

/-! Exact reflection energy of a velocity-linear observable, including critical points. -/

public section

open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
open Weighted SecondOrder


@[expose] noncomputable def jumpRoot (f : Phase E → ℝ) (z : Phase E) :=
  √|b.signed z| / 2 * (f (b.turn z) - f z)

@[expose] noncomputable def veloc (f : E → ℝ) (z : Phase E) :=
  part z.2 f z.1

omit [MeasurableSpace E] [BorelSpace E] in
theorem jumpRoot_sq (f : E → ℝ) (x v : E) :
    b.jumpRoot (veloc f) (x,v) ^ 2 =
      (part (b.G x) f x ^ 2 / ‖b.G x‖) *
        |⟪‖b.G x‖⁻¹ • b.G x,v⟫| ^ 3 := by
  have he : b.signed (x,v) = ⟪v,b.G x⟫ := rfl
  rw [jumpRoot,he,mul_pow,div_pow,sq_sqrt (abs_nonneg _)]
  by_cases h : b.G x = 0
  · simp [h]
  have hn := norm_ne_zero_iff.mpr h
  simp only [veloc,turn,Geometry.reflect,part,map_sub,map_smul,smul_eq_mul,
    real_inner_smul_left,real_inner_comm v (b.G x),abs_mul,abs_inv,abs_norm]
  rw [mul_pow _ _ 3,show |⟪v,b.G x⟫| ^ 3 = |⟪v,b.G x⟫| * ⟪v,b.G x⟫ ^ 2 by
    rw [← sq_abs ⟪v,b.G x⟫]; ring]
  field_simp
  ring

theorem jumpRoot_moment (f : E → ℝ) (x : E) :
    Integrable (fun v => b.jumpRoot (veloc f) (x,v) ^ 2) (stdGaussian E) ∧
    (∫ v, b.jumpRoot (veloc f) (x,v) ^ 2 ∂stdGaussian E) =
      √(8/π) * (part (b.G x) f x ^ 2 / ‖b.G x‖) := by
  simp_rw [b.jumpRoot_sq]
  by_cases h : b.G x = 0
  · simp [h]
  have hu : ‖‖b.G x‖⁻¹ • b.G x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖b.G x‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hi := Integrable.of_integral_ne_zero ((velocity_cubic hu).trans_ne (by positivity))
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,velocity_cubic hu,mul_comm]


variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) {f : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem lap_sq_le_hess (f : E → ℝ) (x : E) :
    lap e f x ^ 2 ≤ (Fintype.card ι : ℝ) * hessSq e f x := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ))
    (fun i => part (e i) (part (e i) f) x)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (f := fun j => (part (e i) (part (e j) f) x)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

omit [MeasurableSpace E] [BorelSpace E] in
theorem normal_point (hd : 1 ≤ (Fintype.card ι : ℝ)) (f : E → ℝ) (x : E) :
    let s := √(Fintype.card ι : ℝ)
    part (b.G x) f x ^ 2 ≤ (1+s)*(s*hessSq e f x + b.positionL e f x ^ 2) := by
  let s := √(Fintype.card ι : ℝ)
  have hs : 0 < s := sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hh : lap e f x ^ 2 ≤ s^2 * hessSq e f x := by
    rw [show s^2 = (Fintype.card ι : ℝ) from sq_sqrt (by positivity)]
    exact lap_sq_le_hess e f x
  change _ ≤ (1+s)*(s*hessSq e f x + b.positionL e f x ^ 2)
  unfold positionL
  apply le_of_mul_le_mul_left _ hs
  linarith only [hh,mul_le_mul_of_nonneg_left hh hs.le,
    sq_nonneg (lap e f x - s*(part (b.G x) f x - lap e f x))]

theorem normal_bound (hf : SecondOrder.Test f) (hd : 1 ≤ (Fintype.card ι : ℝ))
    (hz : 0 < ∫ x, b.U x) :
    let μ := law volume b.U
    Integrable (fun x => part (b.G x) f x ^ 2) μ ∧
    (∫ x, part (b.G x) f x ^ 2 ∂μ) ≤
      (1+√(Fintype.card ι : ℝ))^2 * ∫ x, b.positionL e f x ^ 2 ∂μ := by
  let μ := law volume b.U
  have : IsProbabilityMeasure μ := Weighted.probability
    (Integrable.of_integral_ne_zero hz.ne') (fun x => (exp_pos _).le) hz
  let s := √(Fintype.card ι : ℝ)
  have hd' (i j) := ((hf.partial (e j)).partial (e i)).smooth.continuous
  have hc : Continuous (fun x => part (b.G x) f x) :=
    (hf.smooth.continuous_fderiv (by simp)).clm_apply b.continuous_G
  have hH : Integrable (hessSq e f) μ := by
    apply (show Continuous (hessSq e f) by unfold hessSq; fun_prop).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hf.compact.isCompact
    intro x hx
    by_contra h
    have h₀ (i j) := (zero_part h (e i) (e j)).2
    exact hx (by simp [hessSq,h₀])
  have hL : Integrable (fun x => b.positionL e f x ^ 2) μ := by
    apply (show Continuous (fun x => b.positionL e f x ^ 2) by
      unfold positionL lap; fun_prop).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hf.compact.isCompact
    intro x hx
    by_contra h
    have h₀ (i) := (zero_part h (e i) (e i)).2
    exact hx (by simp [positionL,lap,h₀,(zero_part h (b.G x) 0).1])
  have hi : Integrable (fun x => (1+s)*(s*hessSq e f x+(b.positionL e f x)^2)) μ :=
    ((hH.const_mul s).add hL).const_mul _
  have hq : Integrable (fun x => part (b.G x) f x ^ 2) μ := by
    apply hi.mono' (hc.pow 2).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Pi.pow_apply,Real.norm_eq_abs,abs_sq]
    exact b.normal_point e hd f x
  refine ⟨hq,(integral_mono hq hi (b.normal_point e hd f)).trans ?_⟩
  erw [integral_const_mul,integral_add (hH.const_mul s) hL,integral_const_mul]
  have hbo : (∫ x, hessSq e f x ∂μ) ≤ ∫ x, b.positionL e f x ^ 2 ∂μ :=
    b.compact_bochner e hz hf
  refine (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hbo (show 0 ≤ s from sqrt_nonneg _)) _) (by positivity)).trans_eq ?_
  unfold s μ
  ring

end BPS.Blocks
