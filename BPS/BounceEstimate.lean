module

public import BPS.BounceGreen

/-! Position gradient bound and sharp Gaussian bounce estimate. -/

public section

open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
open Weighted SecondOrder


variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) {f : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact_grad_cont (hf : SecondOrder.Test f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hf.smooth.continuous_fderiv (by simp))

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact_grad_support (hf : SecondOrder.Test f) :
    HasCompactSupport (gradient f) := by
  apply HasCompactSupport.of_support_subset_isCompact hf.compact.isCompact
  intro x hx
  by_contra h
  exact hx (by simp [gradient,fderiv_of_notMem_tsupport ℝ h])

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cs_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (∫ x, F x * G x ∂μ)^2 ≤ (∫ x, F x ^ 2 ∂μ) * ∫ x, G x ^ 2 ∂μ := by
  let U := hF.toLp _
  let V := hG.toLp _
  have he {H : X → ℝ} (h : MemLp H 2 μ) : ‖h.toLp H‖^2 = ∫ x, H x ^ 2 ∂μ := by
    rw [Flow.square]
    exact integral_congr_ae (h.coeFn_toLp.mono fun _ hx => congrArg (· ^ 2) hx)
  have hi : (∫ x, F x * G x ∂μ) = ⟪U,V⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp,hG.coeFn_toLp] with x h k
    rw [Real.inner_apply,← h,← k]
  rw [hi,← he hF,← he hG,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

omit [CompleteSpace D] in
theorem grad_mem (hf : SecondOrder.Test f) (hz : 0 < ∫ x, b.U x) :
    MemLp (fun x => ‖gradient f x‖) 2 (law volume b.U) := by
  have : IsProbabilityMeasure (law volume b.U) := Weighted.probability
    (Integrable.of_integral_ne_zero hz.ne') (fun x => (exp_pos _).le) hz
  obtain ⟨C,hC⟩ := (compact_grad_support hf).exists_bound_of_continuous (compact_grad_cont hf)
  exact MemLp.of_bound (compact_grad_cont hf).norm.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa using hC x)

omit [MeasurableSpace E] [BorelSpace E] in
theorem positionL_continuous (hf : SecondOrder.Test f) : Continuous (b.positionL e f) := by
  have hd' (i j) := ((hf.partial (e j)).partial (e i)).smooth.continuous
  have hc : Continuous (fun x => part (b.G x) f x) :=
    (hf.smooth.continuous_fderiv (by simp)).clm_apply b.continuous_G
  unfold positionL lap
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem positionL_support (hf : SecondOrder.Test f) : HasCompactSupport (b.positionL e f) := by
  apply HasCompactSupport.of_support_subset_isCompact hf.compact.isCompact
  intro x hx
  by_contra h
  have h₀ (i) := (zero_part h (e i) (e i)).2
  exact hx (by simp [positionL,lap,h₀,(zero_part h (b.G x) 0).1])

theorem compact_L_mem (hf : SecondOrder.Test f) (hz : 0 < ∫ x, b.U x) :
    MemLp (b.positionL e f) 2 (law volume b.U) := by
  have : IsProbabilityMeasure (law volume b.U) := Weighted.probability
    (Integrable.of_integral_ne_zero hz.ne') (fun x => (exp_pos _).le) hz
  have h := b.positionL_continuous e hf
  obtain ⟨C,hC⟩ := (b.positionL_support e hf).exists_bound_of_continuous h
  exact MemLp.of_bound h.aestronglyMeasurable C (ae_of_all _ hC)

/-- Green's identity, centering and Poincaré give a gradient bound
for arbitrary compact tests; no Poisson inverse is assumed. -/
theorem compact_grad_gap {a : ℝ} (hf : SecondOrder.Test f) (ha : 0 < a)
    (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x) :
    a * (∫ x, ‖gradient f x‖ ^ 2 ∂law volume b.U) ≤
      ∫ x, (b.positionL e f x)^2 ∂law volume b.U := by
  let μ := law volume b.U
  have : IsProbabilityMeasure μ := Weighted.probability
    (Integrable.of_integral_ne_zero hz.ne') (fun x => (exp_pos _).le) hz
  let c := (∫ x, b.U x * f x)/(∫ x, b.U x)
  let R := ∫ x, ‖gradient f x‖^2 ∂μ
  let S := ∫ x, (b.positionL e f x)^2 ∂μ
  let P := ∫ x, (f x - c)^2 ∂μ
  obtain ⟨C,hC⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  have hF : MemLp f 2 μ := MemLp.of_bound hf.smooth.continuous.aestronglyMeasurable C
    (ae_of_all _ hC)
  have hp : a * P ≤ R := by
    have hp' := hpi f (gradient f) (hf.smooth.of_le (by simp)) (fun x => (hf.smooth.differentiable (by simp) x).hasGradientAt)
      (b.raw_integrable hz hF.integrable_sq) (b.raw_integrable hz (b.grad_mem hf hz).integrable_sq)
    have hw (w : E → ℝ) : (∫ x, w x ∂μ) =
        (∫ x, b.U x * w x) / (∫ x, b.U x) := by
      simpa only [setIntegral_univ] using Weighted.weighted_event b.measurable
        (fun _ => (exp_pos _).le) hz MeasurableSet.univ w
    rw [show P = _ from hw (fun x => (f x - c)^2),show R = _ from hw (fun x => ‖gradient f x‖^2),
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hp' hz.le
  have hs : 0 ≤ S := integral_nonneg (fun _ => sq_nonneg _)
  have hr : 0 ≤ R := integral_nonneg (fun _ => sq_nonneg _)
  have hFC : MemLp (fun x => f x - c) 2 μ := hF.sub (memLp_const c)
  have hcs : R^2 ≤ S * P := by
    have h := cs_square (b.compact_L_mem e hf hz) hFC
    rw [b.green_centered e hf (hf.smooth.of_le (by simp)) hz c] at h
    simpa only [real_inner_self_eq_norm_sq] using h
  change a * R ≤ S
  rcases hr.eq_or_lt with h|h
  · rwa [← h,mul_zero]
  apply le_of_mul_le_mul_right _ h
  linarith only [mul_le_mul_of_nonneg_left hp hs,mul_le_mul_of_nonneg_left hcs ha.le]


omit [MeasurableSpace E] [BorelSpace E] in
theorem quotient_le_product (u : E) (f : E → ℝ) (x : E) :
    part u f x ^ 2 / ‖u‖ ≤ |part u f x| * ‖gradient f x‖ := by
  by_cases h : u = 0
  · rw [h,norm_zero,div_zero]
    positivity
  rw [div_le_iff₀ (norm_pos_iff.mpr h),← sq_abs,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [part,inner_gradient_left] using abs_real_inner_le_norm (gradient f x) u

theorem jumpRoot_measurable (hf : SecondOrder.Test f) : Measurable (b.jumpRoot (veloc f)) := by
  have hc := b.continuous_G
  have hm : Measurable (veloc f) :=
    (((hf.smooth.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd).measurable
  have ht := b.turn_meas
  unfold jumpRoot signed
  fun_prop

theorem bounce_product {a : ℝ} (hf : SecondOrder.Test f) (ha : 0 < a)
    (hpi : b.Poincare volume a) (hd : 1 ≤ (Fintype.card ι : ℝ)) (hz : 0 < ∫ x, b.U x) :
    let μ := law volume b.U
    let P := fun x => |part (b.G x) f x| * ‖gradient f x‖
    Integrable P μ ∧ √a * (∫ x, P x ∂μ) ≤
      (1+√(Fintype.card ι : ℝ)) * ∫ x, (b.positionL e f x)^2 ∂μ := by
  let μ := law volume b.U
  have hf' : MemLp (fun x => |part (b.G x) f x|) 2 μ := by
    have h : Continuous (fun x => part (b.G x) f x) :=
      (hf.smooth.continuous_fderiv (by simp)).clm_apply b.continuous_G
    rw [memLp_two_iff_integrable_sq h.abs.aestronglyMeasurable]
    simp_rw [sq_abs]
    exact (b.normal_bound e hf hd hz).1
  have hg := b.grad_mem hf hz
  refine ⟨hf'.integrable_mul hg,?_⟩
  have hcs := cs_square hf' hg
  simp_rw [sq_abs] at hcs
  have h₁ := (b.normal_bound e hf hd hz).2
  have h₂ := b.compact_grad_gap e hf ha hpi hz
  let d := 1+√(Fintype.card ι : ℝ)
  let R := ∫ x, ‖gradient f x‖^2 ∂μ
  let S := ∫ x, (b.positionL e f x)^2 ∂μ
  let P := ∫ x, |part (b.G x) f x| * ‖gradient f x‖ ∂μ
  have hs : 0 ≤ S := integral_nonneg (fun _ => sq_nonneg _)
  have hr : 0 ≤ R := integral_nonneg (fun _ => sq_nonneg _)
  change √a * P ≤ d * S
  apply le_of_sq_le_sq _ (by unfold d; positivity)
  rw [mul_pow,sq_sqrt ha.le,mul_pow]
  change P^2 ≤ _ at hcs
  change a * R ≤ S at h₂
  change _ ≤ d^2 * S at h₁
  exact (mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_right h₁ hr)) ha.le).trans (by
      linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ d^2*S)])

theorem compact_bounce {a : ℝ} (hf : SecondOrder.Test f) (ha : 0 < a)
    (hpi : b.Poincare volume a) (hd : 1 ≤ (Fintype.card ι : ℝ)) (hz : 0 < ∫ x, b.U x) :
    let J := b.jumpRoot (veloc f)
    MemLp J 2 b.phaseLaw ∧
    √a * (∫ z, J z ^ 2 ∂b.phaseLaw) ≤
      Parity.bounce (Fintype.card ι)^2 * ∫ x, (b.positionL e f x)^2 ∂law volume b.U := by
  let μ := law volume b.U
  have : IsProbabilityMeasure μ := Weighted.probability
    (Integrable.of_integral_ne_zero hz.ne') (fun x => (exp_pos _).le) hz
  let P := fun x => |part (b.G x) f x| * ‖gradient f x‖
  let H := fun x => part (b.G x) f x ^ 2 / ‖b.G x‖
  let J := b.jumpRoot (veloc f)
  obtain ⟨hP,ht⟩ := b.bounce_product e hf ha hpi hd hz
  have hG := b.continuous_G
  have h : Continuous (fun x => part (b.G x) f x) :=
    (hf.smooth.continuous_fderiv (by simp)).clm_apply hG
  have hH : Integrable H μ := by
    apply hP.mono' ((h.measurable.pow_const 2).div hG.norm.measurable).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Pi.div_apply,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ part (b.G x) f x ^ 2 / ‖b.G x‖)]
    exact quotient_le_product _ _ _
  have hm : Measurable J := b.jumpRoot_measurable hf
  have hi : Integrable (fun z => J z ^ 2) b.phaseLaw := by
    rw [integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => (b.jumpRoot_moment f x).1,?_⟩
    simp_rw [Real.norm_eq_abs,abs_sq,J,fun x => (b.jumpRoot_moment f x).2]
    exact hH.const_mul _
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi,?_⟩
  rw [integral_prod _ hi,Parity.bounce,sq_sqrt (by positivity : (0:ℝ) ≤
    √(8/π)*(1+√(Fintype.card ι : ℝ)))]
  simp_rw [J,fun x => (b.jumpRoot_moment f x).2,integral_const_mul]
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (integral_mono hH hP (fun x => quotient_le_product _ _ _))
      (sqrt_nonneg _)).trans ht) (sqrt_nonneg _)

end BPS.Blocks
