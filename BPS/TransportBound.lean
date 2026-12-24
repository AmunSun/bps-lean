module

public import BPS.PositionBound
public import BPS.TraceBound
public import BPS.Wick
public import BPS.Parity

/-! Sharp transport coefficient on compact position tests. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}


open Weighted SecondOrder
variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
variable {f : E → ℝ}

@[expose] noncomputable def normalCoord (x : E) (i : ι) :=
  ⟪e i,‖b.G x‖⁻¹ • b.G x⟫

omit [MeasurableSpace E] [BorelSpace E] in
theorem normal_coord (x : E) :
    (∑ i, b.normalCoord e x i ^ 2) = 1 ∨ b.normalCoord e x = 0 := by
  by_cases h : b.G x = 0
  · right
    ext i
    simp [normalCoord,h]
  left
  have hn := norm_ne_zero_iff.mpr h
  have hu := e.sum_sq_norm_inner_right (‖b.G x‖⁻¹ • b.G x)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖b.G x‖⁻¹),
    inv_mul_cancel₀ hn,one_pow] at hu
  simpa only [normalCoord,Real.norm_eq_abs,sq_abs] using hu

@[expose] noncomputable def transportMatrix (f : E → ℝ) (x : E) (i j : ι) :=
  part (e i) (part (e j) f) x - part (b.G x) f x *
    (b.normalCoord e x i * b.normalCoord e x j)

@[expose] noncomputable def positionL (f : E → ℝ) (x : E) :=
  part (b.G x) f x - lap e f x

theorem transport_point (hf : SecondOrder.Test f) (hd : 1 ≤ (Fintype.card ι : ℝ)) (x : E) :
    let s := √(Fintype.card ι : ℝ)
    ‖Velocity.quadratic e (b.transportMatrix e f x)‖^2 ≤
      2*(1+s)*(s*hessSq e f x+(b.positionL e f x)^2) := by
  have hsym (i j) : b.transportMatrix e f x i j = b.transportMatrix e f x j i := by
    rw [transportMatrix,transportMatrix,hf.commute (e i) (e j),mul_comm (b.normalCoord e x i)]
  let s := √(Fintype.card ι : ℝ)
  have hs : 0 < s := sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have he : s^2 = (Fintype.card ι : ℝ) := sq_sqrt (by positivity)
  have h := corrected_square (fun i j => part (e i) (part (e j) f) x)
    _ (b.normal_coord e x) (b.positionL e f x) s hs he (hd.trans_eq he.symm)
  have hc : (∑ k, part (e k) (part (e k) f) x) + b.positionL e f x = part (b.G x) f x := by
    rw [positionL,lap,add_sub_cancel]
  rw [hc] at h
  dsimp only
  rw [Velocity.quadratic_norm _ _ hsym,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)


theorem compact_transport (hf : SecondOrder.Test f) (hd : 1 ≤ (Fintype.card ι : ℝ))
    (hz : 0 < ∫ x, b.U x) :
    let μ := law volume b.U
    let Q := fun x => Velocity.quadratic e (b.transportMatrix e f x)
    Integrable (fun x => ‖Q x‖^2) μ ∧
    (∫ x, ‖Q x‖^2 ∂μ) ≤
      Parity.transport (Fintype.card ι)^2 * ∫ x, (b.positionL e f x)^2 ∂μ := by
  let μ := law volume b.U
  have : IsProbabilityMeasure μ := Weighted.probability
    (Integrable.of_integral_ne_zero hz.ne') (fun x => (exp_pos _).le) hz
  let s := √(Fintype.card ι : ℝ)
  let Q := fun x => Velocity.quadratic e (b.transportMatrix e f x)
  have hp (i) := (hf.partial (e i)).smooth.continuous
  have hd' (i j) := ((hf.partial (e j)).partial (e i)).smooth.continuous
  have hg := b.continuous_G
  have hn (i) : Measurable (fun x => b.normalCoord e x i) := by
    unfold normalCoord
    fun_prop
  have hc : Continuous (fun x => part (b.G x) f x) :=
    (hf.smooth.continuous_fderiv (by simp)).clm_apply hg
  have hm : StronglyMeasurable Q := by
    have hM (i j) : StronglyMeasurable (fun x => b.transportMatrix e f x i j) := by
      apply Measurable.stronglyMeasurable
      exact (hd' i j).measurable.sub (hc.measurable.mul ((hn i).mul (hn j)))
    unfold Q Velocity.quadratic
    fun_prop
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
  have hi : Integrable (fun x => 2*(1+s)*(s*hessSq e f x+(b.positionL e f x)^2)) μ :=
    ((hH.const_mul s).add hL).const_mul _
  have hq : Integrable (fun x => ‖Q x‖^2) μ := by
    apply hi.mono' (hm.norm.measurable.pow_const _).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_sq]
    exact b.transport_point e hf hd x
  refine ⟨hq,(integral_mono hq hi (b.transport_point e hf hd)).trans ?_⟩
  erw [integral_const_mul,integral_add (hH.const_mul s) hL,integral_const_mul]
  have hbo : (∫ x, hessSq e f x ∂μ) ≤ ∫ x, b.positionL e f x ^ 2 ∂μ :=
    b.compact_bochner e hz hf
  refine (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hbo (show 0 ≤ s from sqrt_nonneg _)) _) (by positivity)).trans_eq ?_
  rw [Parity.transport,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold s μ
  ring

end BPS.Blocks
