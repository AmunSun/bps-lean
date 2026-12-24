module

public import BPS.GradientSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.CDF

/-! A localized Fisher information estimate by translating the density.
Only the coordinate curvature on the segment of the shift is charged.
No pointwise Hessian or formal integration by parts is required. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
namespace BPS.Denoise
open Weighted

theorem sym_exp (s : ℝ) : 2+s^2 ≤ exp s + exp (-s) := by
  have h := pow_le_pow_left₀ (abs_nonneg (s/2))
    (self_le_sinh_iff.mpr (abs_nonneg (s/2))) 2
  rw [sq_abs,sinh_sq,cosh_abs] at h
  have hc := cosh_two_mul (s/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cosh_eq s,sinh_sq] at hc
  linarith

theorem two_shifts {s c C t u v : ℝ} (hc : c ≤ C)
    (hu : s-c*t^2/2 ≤ u) (hv : -s-c*t^2/2 ≤ v) :
    2 + exp (-(C*t^2/2))*s^2 ≤ exp u + exp v + c*t^2 := by
  have he := add_le_add (exp_le_exp.mpr hu) (exp_le_exp.mpr hv)
  rw [sub_eq_add_neg,sub_eq_add_neg,exp_add,exp_add (-s),← add_mul] at he
  have h₁ := mul_le_mul_of_nonneg_right (sym_exp s) (exp_pos (-(c*t^2/2))).le
  have h₂ := exp_le_exp.mpr (show -(C*t^2/2) ≤ -(c*t^2/2) by
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg t)])
  linarith only [he,h₁,add_one_le_exp (-(c*t^2/2)),mul_le_mul_of_nonneg_right h₂ (sq_nonneg s)]

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

noncomputable def shift (v x : E) := exp (b.V x - b.V (x+v))

theorem shift_integral (hz : 0 < ∫ x, b.U x) (v : E) :
    (∫ x, shift b v x ∂law volume b.U) = 1 := by
  have h := weighted_event b.measurable (fun _ => (exp_pos _).le) hz MeasurableSet.univ (shift b v)
  have he (x) : b.U x * shift b v x = b.U (x+v) := by
    rw [shift,Blocks.U,Blocks.U,← exp_add]
    ring_nf
  simp_rw [setIntegral_univ,he] at h
  rwa [integral_add_right_eq_self,div_self hz.ne'] at h

noncomputable def localK (e : E) (k t : ℝ) (x : E) :=
  5 + {z : E | ⟪e,z⟫ ≤ t}.indicator (fun _ => k) x

def LocalModel (e : E) (k : ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ (x : E) (s : ℝ), |s| = t →
    b.V (x+s • e) ≤ b.V x + s*⟪e,b.G x⟫ + localK e k t x*t^2/2

variable {b} {e : E} {k : ℝ} [IsProbabilityMeasure (law volume b.U)]

theorem LocalModel.translate (h : LocalModel b e k) (hk : 0 ≤ k)
    (hz : 0 < ∫ x, b.U x) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => ⟪e,b.G x⟫^2) (law volume b.U) ∧
    exp (-((5+k)*t^2/2))*(∫ x, ⟪e,b.G x⟫^2 ∂law volume b.U) ≤
      5 + (law volume b.U).real {x | ⟪e,x⟫ ≤ t}*k := by
  let μ := law volume b.U
  let S := {x | ⟪e,x⟫ ≤ t}
  let c := exp (-((5+k)*t^2/2))*t^2
  let g := fun x => ⟪e,b.G x⟫^2
  let v := (-t) • e
  let w := t • e
  have hc : 0 < c := by unfold c; positivity
  have hm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hu (x) : 2+c*g x ≤ shift b v x + shift b w x + localK e k t x*t^2 := by
    have h₁ := h t ht x (-t) (by rw [abs_neg,abs_of_pos ht])
    have h₂ := h t ht x t (abs_of_pos ht)
    have hl : localK e k t x ≤ 5+k := by unfold localK indicator; split <;> linarith
    unfold shift v w c g
    rw [mul_assoc,← mul_pow]
    exact two_shifts hl (by linarith) (by linarith)
  have hI (v) : Integrable (shift b v) μ :=
    Integrable.of_integral_ne_zero ((shift_integral b hz v).trans_ne one_ne_zero)
  have hj : Integrable (localK e k t) μ :=
    (integrable_const _).add ((integrable_const _).indicator hm)
  have hR := ((hI v).add (hI w)).add (hj.mul_const (t^2))
  have hg : Integrable g μ := by
    apply (hR.div_const c).mono'
    · have := b.continuous_G
      unfold g; fun_prop
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g x from sq_nonneg _)]
    change g x ≤ (shift b v x + shift b w x + localK e k t x*t^2)/c
    rw [le_div_iff₀ hc]
    linarith [hu x]
  have hle := integral_mono ((integrable_const 2).add (hg.const_mul c)) hR hu
  have hk' : (∫ x, localK e k t x ∂μ) = 5+μ.real S*k := by
    unfold localK
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),
      integral_indicator hm,setIntegral_const,smul_eq_mul,integral_const,probReal_univ,one_smul]
  simp only [Pi.add_apply] at hle
  erw [integral_add (integrable_const 2) (hg.const_mul c),
    integral_add ((hI v).add (hI w)) (hj.mul_const (t^2)),
    integral_add (hI v) (hI w),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_mul_const,hk',shift_integral b hz,shift_integral b hz] at hle
  refine ⟨hg,?_⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  unfold c g S μ at hle
  linarith only [hle]

theorem LocalModel.fisher (h : LocalModel b e k) (hk : 0 ≤ k)
    (hz : 0 < ∫ x, b.U x) :
    Integrable (fun x => ⟪e,b.G x⟫^2) (law volume b.U) ∧
    (∫ x, ⟪e,b.G x⟫^2 ∂law volume b.U) ≤
      5 + (law volume b.U).real {x | ⟪e,x⟫ ≤ 0}*k := by
  refine ⟨(h.translate hk hz one_pos).1,?_⟩
  let μ := law volume b.U
  let f := fun x => ⟪e,x⟫
  have hf : Measurable f := by unfold f; fun_prop
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hc : Tendsto (fun t => μ.real {x | f x ≤ t}) (𝓝[>] 0) (𝓝 (μ.real {x | f x ≤ 0})) := by
    have he : (fun t => μ.real {x | f x ≤ t}) = cdf (μ.map f) := by
      funext t
      rw [cdf_eq_real,map_measureReal_apply hf measurableSet_Iic]
      rfl
    rw [he,show μ.real {x | f x ≤ 0} = cdf (μ.map f) 0 from congrFun he 0]
    exact ((cdf (μ.map f)).right_continuous 0).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hl : Tendsto (fun t : ℝ => exp (-((5+k)*t^2/2))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun t : ℝ => exp (-((5+k)*t^2/2))) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have he := le_of_tendsto_of_tendsto (hl.mul_const (∫ x, ⟪e,b.G x⟫^2 ∂μ))
    ((hc.mul_const k).const_add 5) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (h.translate hk hz ht).2)
  rwa [one_mul] at he

theorem gradient_bound {n : ℕ} (basis : OrthonormalBasis (Fin n) ℝ E)
    (hk : 0 ≤ k) (hz : 0 < ∫ x, b.U x)
    (h : ∀ i, LocalModel b (basis i) k) :
    Integrable (fun x => ‖b.G x‖^2) (law volume b.U) ∧
    (∫ x, ‖b.G x‖^2 ∂law volume b.U) ≤
      5*n + k * ∑ i, (law volume b.U).real {x | ⟪basis i,x⟫ ≤ 0} := by
  have hi := fun i => ((h i).fisher hk hz).1
  simp_rw [← basis.sum_sq_norm_inner_right,Real.norm_eq_abs,sq_abs]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine (Finset.sum_le_sum (fun i _ => ((h i).fisher hk hz).2)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_mul]
  ring

open Moreau
variable {n : ℕ}

omit [IsProbabilityMeasure (law volume b.U)] [MeasurableSpace E] [BorelSpace E] [CompleteSpace D] [FiniteDimensional ℝ E] in
theorem wall_flat (basis : OrthonormalBasis (Fin n) ℝ E)
    (hS : ∀ x, x ∈ b.S ↔ ∀ j, 0 ≤ ⟪basis j,x⟫)
    (h₀ : ∀ x ∈ b.S, b.h x = 0) (x : E) (i : Fin n) (hx : 0 ≤ ⟪basis i,x⟫) :
    ⟪grad b.prox b.B x,basis i⟫ = 0 := by
  let v := x-b.prox x
  let t := ⟪v,basis i⟫
  have hp := b.residual.mem x
  have hz : b.prox x + t • basis i ∈ b.S := by
    rw [hS]
    intro j
    rw [inner_add_right,real_inner_smul_right]
    by_cases h : j = i
    · subst j
      rw [real_inner_self_eq_norm_sq,basis.orthonormal.norm_eq_one]
      unfold t v
      rw [inner_sub_left,real_inner_comm (basis i) x,real_inner_comm (basis i) (b.prox x)]
      linarith
    rw [basis.orthonormal.2 h,mul_zero,add_zero]
    exact (hS _).mp hp j
  have hs := b.residual.support x hz
  rw [add_sub_cancel_left,real_inner_smul_right,grad,real_inner_smul_left,h₀ _ hz,h₀ _ hp] at hs
  change t*(b.B*t) ≤ 0-0 at hs
  have hl : t = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    apply le_antisymm _ (sq_nonneg _)
    apply le_of_mul_le_mul_left _ b.pos
    linarith
  rw [grad,real_inner_smul_left]
  exact mul_eq_zero_of_right _ hl

omit [IsProbabilityMeasure (law volume b.U)] [MeasurableSpace E] [BorelSpace E] in
theorem orthant_local (basis : OrthonormalBasis (Fin n) ℝ E)
    (hS : ∀ x, x ∈ b.S ↔ ∀ j, 0 ≤ ⟪basis j,x⟫)
    (h₀ : ∀ x ∈ b.S, b.h x = 0) (hK : b.L^2*‖b.K‖^2+b.α ≤ 5)
    (i : Fin n) : LocalModel b (basis i) b.B := by
  intro t ht x s hs
  let y := x+s • basis i
  have he : y-x = s • basis i := add_sub_cancel_left _ _
  have hn : ‖y-x‖^2 = t^2 := by
    rw [he,norm_smul,Real.norm_eq_abs,hs,basis.orthonormal.norm_eq_one,mul_one]
  have hu : value b.h b.prox b.B y - value b.h b.prox b.B x -
      ⟪grad b.prox b.B x,y-x⟫ ≤
      {z : E | ⟪basis i,z⟫ ≤ t}.indicator (fun _ => b.B) x * t^2/2 := by
    by_cases hx : ⟪basis i,x⟫ ≤ t
    · rw [indicator_of_mem hx,← hn]
      exact (b.residual.model x y).2
    have hx' : 0 ≤ ⟪basis i,x⟫ := ht.le.trans (le_of_not_ge hx)
    have hy : 0 ≤ ⟪basis i,y⟫ := by
      unfold y
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
        basis.orthonormal.norm_eq_one]
      linarith [neg_le_abs s]
    have hv := (b.residual.model y x).1
    rw [← neg_sub y x,he,inner_neg_right,real_inner_smul_right,
      wall_flat basis hS h₀ y i hy] at hv
    rw [indicator_of_notMem hx,he,real_inner_smul_right,wall_flat basis hS h₀ x i hx']
    linarith
  have h₁ := ((b.first.model.pull (sq_nonneg _) b.K) x y).2
  have h₂ := (Moreau.quadratic b.α b.o b.ha x y).2
  have h₃ : ⟪b.G x,y-x⟫ = s*⟪basis i,b.G x⟫ := by
    rw [he,real_inner_smul_right,real_inner_comm]
  rw [Blocks.G,inner_add_left,inner_add_left] at h₃
  rw [hn] at h₁ h₂
  change b.V y ≤ _
  unfold Blocks.V Blocks.G localK
  dsimp only at h₁ h₂
  linarith only [h₁,h₂,h₃,hu,mul_le_mul_of_nonneg_right hK (sq_nonneg t)]

end BPS.Denoise
