module

public import BPS.PathFisher
public import BPS.PathMass

/-! Direct marginal comparison by integrating over translations parallel
to one axis. This avoids assuming a regular conditional density. -/
@[expose] public section
open Real MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Denoise
open Weighted Moreau

noncomputable def tailWeight (d : ℝ) :=
  (Iic (0:ℝ)).indicator (fun r => 9*Orthant.bell (18*d^2) r)

theorem tail_integral {d : ℝ} (hd : 0 < d) (r : ℝ) :
    (∫⁻ t, ENNReal.ofReal (tailWeight d (r-t))) ≤ ENNReal.ofReal (3/d) := by
  have ha : 0 < 18*d^2 := by positivity
  have hp (x) : 0 ≤ tailWeight d x :=
    indicator_nonneg (fun _ _ => mul_nonneg (by norm_num) (exp_pos _).le) _
  have hi : Integrable (tailWeight d) :=
    ((Orthant.bell_integrable ha).const_mul _).indicator measurableSet_Iic
  have hj : Integrable (fun t => tailWeight d (r-t)) := by
    simpa [sub_eq_add_neg] using (hi.comp_add_left r).comp_neg
  rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun _ => hp _),
    integral_sub_left_eq_self,tailWeight,integral_indicator measurableSet_Iic,
    integral_const_mul,← neg_zero (G := ℝ),← integral_comp_neg_Ioi]
  have he : (fun t => Orthant.bell (18*d^2) (-t)) = Orthant.bell (18*d^2) := by
    funext; simp [Orthant.bell]
  rw [he,Orthant.bell_half ha]
  apply ENNReal.ofReal_le_ofReal
  have hz : Orthant.Z (18*d^2) ≤ 1/(3*d) := by
    rw [Orthant.Z,sqrt_le_left (by positivity),div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg d)]
  refine (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 9)).trans ?_
  field_simp
  norm_num

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D}

theorem marginal {d : ℝ} (hd : 0 < d) (e : E) (he : ‖e‖ = 1)
    (hz : 0 < ∫ x, b.U x)
    (h : ∀ (x : E), ⟪e,x⟫ ≤ 0 → ∀ s : ℝ, ⟪e,x⟫ + s ∈ Ioc 0 1 →
      b.U x ≤ tailWeight d ⟪e,x⟫ * b.U (x+s • e)) :
    (law volume b.U).real {x | ⟪e,x⟫ ≤ 0} ≤ 3/d := by
  let A := {x | ⟪e,x⟫ ≤ 0}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  let F := fun (x : E) (s : ℝ) => ENNReal.ofReal (tailWeight d ⟪e,x⟫) *
    ENNReal.ofReal (b.U (x+s • e))
  let G := fun (x : E) (s : ℝ) => ENNReal.ofReal (tailWeight d (⟪e,x⟫-s)) *
    ENNReal.ofReal (b.U x)
  have hm : Measurable (tailWeight d) :=
    Measurable.indicator (by unfold Orthant.bell; fun_prop) measurableSet_Iic
  have hu := b.measurable
  have hf : Measurable (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have hg : Measurable (Function.uncurry (fun s x => G x s)) := by
    unfold G Function.uncurry; fun_prop
  have h₁ (x) : ENNReal.ofReal (A.indicator b.U x) ≤ ∫⁻ s, F x s := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      let I := Ioc (-⟪e,x⟫) (1-⟪e,x⟫)
      have hi : volume I = 1 := by simp [I,Real.volume_Ioc,sub_eq_add_neg,add_assoc]
      refine le_trans ?_ (setLIntegral_le_lintegral I _)
      have hb : (∫⁻ _s in I, ENNReal.ofReal (b.U x)) = ENNReal.ofReal (b.U x) := by
        rw [setLIntegral_const,hi,mul_one]
      refine hb.ge.trans ?_
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with s hs
      have hh := h x hx s ⟨by linarith [hs.1],by linarith [hs.2]⟩
      unfold F
      rw [← ENNReal.ofReal_mul' (show 0 ≤ b.U (x+s • e) from (exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hh
    simp [indicator_of_notMem hx]
  have eq (s : ℝ) : (∫⁻ x, F x s) = ∫⁻ x, G x s := by
    rw [← lintegral_add_right_eq_self (fun x => G x s) (s • e)]
    simp [G,F,inner_add_right,real_inner_smul_right,he]
  have hi : Integrable b.U := Integrable.of_integral_ne_zero hz.ne'
  have hw := weighted_event hu (fun _ => (exp_pos _).le) hz hA (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hw
  rw [hw,div_le_iff₀ hz,← integral_indicator hA,
    ← ENNReal.ofReal_le_ofReal_iff (by positivity),ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal (hi.indicator hA)
      (ae_of_all _ (indicator_nonneg (fun _ _ => (exp_pos _).le))),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
  refine (lintegral_mono h₁).trans ?_
  rw [lintegral_lintegral_swap hf.aemeasurable]
  simp_rw [eq]
  rw [lintegral_lintegral_swap hg.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only [G]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left (tail_integral hd _) _

variable {n : ℕ}
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace D] in
theorem penalty_drop (basis : OrthonormalBasis (Fin n) ℝ E)
    (hS : ∀ x, x ∈ b.S ↔ ∀ j, 0 ≤ ⟪basis j,x⟫)
    (h₀ : ∀ x ∈ b.S, b.h x = 0) (i : Fin n)
    (x : E) (hx : ⟪basis i,x⟫ ≤ 0) (s : ℝ) (hs : 0 ≤ ⟪basis i,x⟫+s) :
    value b.h b.prox b.B (x+s • basis i) ≤
      value b.h b.prox b.B x - b.B*⟪basis i,x⟫^2/2 := by
  let e := basis i
  let t := ⟪e,x-b.prox x⟫
  let z := b.prox x + (s+t) • e
  have hp := b.residual.mem x
  have hz : z ∈ b.S := by
    rw [hS]
    intro j
    unfold z e
    rw [inner_add_right,real_inner_smul_right]
    by_cases h : j = i
    · subst j
      rw [real_inner_self_eq_norm_sq,basis.orthonormal.norm_eq_one]
      unfold t e
      rw [inner_sub_right]
      linarith
    rw [basis.orthonormal.2 h,mul_zero,add_zero]
    exact (hS _).mp hp j
  refine (b.residual.best (x+s • e) hz).trans ?_
  change b.h z + b.B*‖x+s • e-z‖^2/2 ≤ _
  rw [value,h₀ _ hz,h₀ _ hp,show x+s • e-z = (x-b.prox x)-t • e by unfold z; module,
    norm_sub_sq_real,norm_smul,Real.norm_eq_abs,real_inner_smul_right,
    real_inner_comm e (x-b.prox x)]
  have he : ‖e‖ = 1 := basis.orthonormal.norm_eq_one _
  rw [he,mul_one,sq_abs]
  have ht : t ≤ ⟪basis i,x⟫ := by
    unfold t e
    rw [inner_sub_right]
    exact sub_le_self _ ((hS _).mp hp i)
  have hl : ⟪basis i,x⟫^2 ≤ t^2 := by nlinarith
  change 0 + b.B*(‖x-b.prox x‖^2-2*(t*t)+t^2)/2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hl b.pos.le]

omit [MeasurableSpace E] [BorelSpace E] in
theorem compare_density (basis : OrthonormalBasis (Fin n) ℝ E)
    (hS : ∀ x, x ∈ b.S ↔ ∀ j, 0 ≤ ⟪basis j,x⟫)
    (h₀ : ∀ x ∈ b.S, b.h x = 0) (hα : b.α = 1)
    (hB : b.B = 36*(n:ℝ)^2) (i : Fin n) (hy : 0 ≤ ⟪basis i,b.o⟫)
    (hedge : ∀ z, ⟪basis i,b.K.adjoint (grad b.p (b.L^2) (b.K z))⟫ ≤ 1)
    (x : E) (hx : ⟪basis i,x⟫ ≤ 0) (s : ℝ) (hs : ⟪basis i,x⟫ + s ∈ Ioc 0 1) :
    b.U x ≤ tailWeight n ⟪basis i,x⟫ * b.U (x+s • basis i) := by
  let e := basis i
  let y := x+s • e
  have h₁ := penalty_drop basis hS h₀ i x hx s hs.1.le
  rw [hB] at h₁
  have h₂ := ((b.first.model.pull (sq_nonneg _) b.K) y x).1
  dsimp only at h₂
  rw [show x-y = -(s • e) by unfold y; abel,inner_neg_right,real_inner_smul_right,
    real_inner_comm e _] at h₂
  have hh := mul_le_mul_of_nonneg_left (hedge y) (show 0 ≤ s by linarith [hs.1])
  have hq : quad b.α b.o y - quad b.α b.o x ≤ 1/2 - ⟪basis i,x⟫^2/2 := by
    have he : ‖e‖ = 1 := basis.orthonormal.norm_eq_one _
    rw [quad,quad,hα,show y-b.o = (x-b.o)+s • e by unfold y; abel,
      norm_add_sq_real,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs,real_inner_smul_right,
      real_inner_comm e _,inner_sub_right]
    unfold e
    linarith only [pow_le_pow_left₀ hs.1.le hs.2 2,
      mul_nonneg (show 0 ≤ s by linarith [hs.1]) hy]
  have hV : b.V y - b.V x ≤ 2 - 18*(n:ℝ)^2 * ⟪basis i,x⟫^2/2 := by
    unfold Blocks.V
    rw [hB]
    unfold y e at *
    linarith only [h₁,h₂,hh,hq,hs.2,sq_nonneg (⟪basis i,x⟫+1),
      sq_nonneg ((n:ℝ)*⟪basis i,x⟫)]
  have h9 : exp 2 ≤ 9 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  rw [tailWeight,indicator_of_mem (show ⟪basis i,x⟫ ∈ Iic 0 from hx)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9
    (show 0 ≤ Orthant.bell _ _ from (exp_pos _).le)) (show 0 ≤ b.U _ from (exp_pos _).le))
  rw [Blocks.U,Blocks.U,Orthant.bell,← exp_add,← exp_add,exp_le_exp]
  unfold y e at hV
  linarith

end BPS.Denoise
