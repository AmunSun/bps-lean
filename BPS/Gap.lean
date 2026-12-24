module

public import BPS.BlockMoments

/-! An integration-by-parts-free proof of a ≤ β by a translated density test.
Only a centered affine test in the Poincaré inequality is needed. -/

public section
open Real MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ E]
  [CompleteSpace D] (b : Blocks E D)

theorem translated (x v : E) :
    b.U (x-v)^2 ≤ exp (b.β*‖v‖^2)*b.U (x-v-v)*b.U x := by
  have h := b.model 0
  have hp := (h (x-v) x).2
  have hm := (h (x-v) (x-v-v)).2
  rw [show x-(x-v) = v by abel] at hp
  rw [show x-v-v-(x-v) = -v by abel,inner_neg_right,norm_neg] at hm
  unfold U
  rw [sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [hp,hm]

theorem shift_test (x v : E) (w : ℝ) :
    2*b.U (x-v)*w ≤ exp (b.β*‖v‖^2)*b.U (x-v-v) + b.U x*w^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < b.U x from exp_pos _)
  linarith only [b.translated x v,sq_nonneg (b.U (x-v)-b.U x*w)]

variable [MeasurableSpace E] [BorelSpace E] {m : Measure E} [Measure.IsAddHaarMeasure m]

/-- Variance bound for a single affine test, clearing the normalization.
Taking c to be its mean is the usual choice. -/
def Direction (m : Measure E) (a : ℝ) : Prop :=
  ∃ (e : E) (c : ℝ), ‖e‖ = 1 ∧
    Integrable (fun x => b.U x * (⟪e,x⟫-c)) m ∧
    Integrable (fun x => b.U x * (⟪e,x⟫-c)^2) m ∧
    a*(∫ x, b.U x * (⟪e,x⟫-c)^2 ∂m) ≤ (∫ x, b.U x ∂m)

theorem shift_integral {a : ℝ} (ha : 0 < a) (hd : b.Direction m a)
    (hz : 0 < ∫ x, b.U x ∂m) (t : ℝ) : 1 + a*t^2 ≤ exp (b.β*t^2) := by
  obtain ⟨e,c,he,h1,h2,hvar⟩ := hd
  let v := t • e
  let f := fun x => b.U x * (⟪e,x⟫-c)
  let g := fun x => b.U x * (⟪e,x⟫-c)^2
  have h0 : Integrable b.U m := Integrable.of_integral_ne_zero hz.ne'
  have hf : Integrable f m := h1
  have hg : Integrable g m := h2
  have hl := ((h0.const_mul (2*(1+a*t^2))).add (hf.const_mul (2*a*t))).comp_sub_right v
  have hr := ((((h0.comp_sub_right v).comp_sub_right v).const_mul (exp (b.β*t^2))).add h0).add
    ((hf.const_mul (2*a*t)).add (hg.const_mul (a^2*t^2)))
  have hh := integral_mono hl hr (by
    intro x
    change 2*(1+a*t^2)*b.U (x-v) + 2*a*t*f (x-v) ≤
      exp (b.β*t^2)*b.U (x-v-v) + b.U x + (2*a*t*f x + a^2*t^2*g x)
    have ht := b.shift_test x v (1+a*t*(⟪e,x⟫-c))
    have hv : ‖v‖^2 = t^2 := by
      unfold v
      rw [norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
    have hv' : ⟪e,v⟫ = t := by
      unfold v
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he]
      ring
    rw [hv] at ht
    unfold f g
    rw [inner_sub_right,hv']
    linarith only [ht])
  simp only [Pi.add_apply] at hh
  erw [integral_add ((h0.comp_sub_right v).const_mul _) ((hf.comp_sub_right v).const_mul _),
    integral_add (((h0.comp_sub_right v).comp_sub_right v).const_mul _ |>.add h0)
      ((hf.const_mul _).add (hg.const_mul _)),
    integral_add (((h0.comp_sub_right v).comp_sub_right v).const_mul _) h0,
    integral_add (hf.const_mul _) (hg.const_mul _)] at hh
  simp only [integral_const_mul,integral_sub_right_eq_self (fun x => b.U (x-v)) v,
    integral_sub_right_eq_self] at hh
  apply le_of_mul_le_mul_right _ hz
  unfold g at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hvar (show 0 ≤ a*t^2 by positivity)]

theorem gap_le_beta {a : ℝ} (ha : 0 < a) (hd : b.Direction m a)
    (hz : 0 < ∫ x, b.U x ∂m) : a ≤ b.β := by
  have hh : HasDerivWithinAt (fun x : ℝ => exp (b.β*x)) b.β (Ioi 0) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul b.β).exp.hasDerivWithinAt (s := Ioi 0))
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hh
  apply ge_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hs := b.shift_integral ha hd hz (√t)
  rw [sq_sqrt ht'.le] at hs
  rw [slope_def_field,sub_zero,mul_zero,exp_zero,le_div_iff₀ ht']
  linarith only [hs]

theorem second_moment (hz : 0 < ∫ x, b.U x ∂m) :
    Integrable (fun x => b.U x*‖x‖^2) m := by
  have hi : Integrable b.U m := Integrable.of_integral_ne_zero hz.ne'
  obtain ⟨R,hR,hh⟩ := b.bounded_level hi
  have hc : ConvexOn ℝ univ b.V := by simpa using (b.model 0).convex
  have hf : Integrable (fun x => b.U ((2:ℝ)⁻¹ • x)) m := by
    apply Integrable.of_integral_ne_zero
    rw [Measure.integral_comp_inv_smul_of_nonneg m b.U (by norm_num : (0:ℝ) ≤ 2),smul_eq_mul]
    positivity
  apply ((hi.const_mul (R^2)).add (hf.const_mul (16*R^2))).mono'
    (b.measurable.mul (measurable_id.norm.pow_const _)).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  have hp : 0 < b.U x := exp_pos _
  change ‖b.U x * ‖x‖^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.le (sq_nonneg _))]
  change b.U x * ‖x‖^2 ≤ R^2*b.U x + 16*R^2*b.U ((2:ℝ)⁻¹ • x)
  by_cases hu : b.V x ≤ b.V 0+1
  · have hs := pow_le_pow_left₀ (norm_nonneg _) (hh x hu) 2
    have hn : 0 ≤ b.U ((2:ℝ)⁻¹ • x) := (exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left hs hp.le,mul_nonneg (sq_nonneg R) hn]
  let t := b.V x - b.V 0
  have ht : 1 < t := by unfold t; linarith
  have ht' : 0 < t := by linarith
  have hx : ‖x‖ ≤ t*R := by
    have h1 := hc.2 (mem_univ x) (mem_univ (0:E)) (inv_pos.mpr ht').le
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht.le)) (by ring)
    rw [smul_zero,add_zero,smul_eq_mul,smul_eq_mul] at h1
    have h2 : b.V (t⁻¹ • x) ≤ b.V 0+1 := by
      have h3 : t⁻¹ * (b.V x-b.V 0) = 1 := inv_mul_cancel₀ ht'.ne'
      linarith only [h1,h3]
    have h4 := hh _ h2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht'),inv_mul_le_iff₀ ht'] at h4
    exact h4
  have hu' : b.U x * exp (t/2) ≤ b.U ((2:ℝ)⁻¹ • x) := by
    have h1 := hc.2 (mem_univ x) (mem_univ (0:E))
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
    rw [smul_zero,add_zero,smul_eq_mul,smul_eq_mul] at h1
    rw [U,U,← exp_add,exp_le_exp]
    unfold t
    linarith only [h1]
  have hs := pow_le_pow_left₀ (show 0 ≤ t/4 by positivity)
    (show t/4 ≤ exp (t/4) by linarith [add_one_le_exp (t/4)]) 2
  rw [sq (exp _),← exp_add,show t/4+t/4=t/2 by ring] at hs
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hp.le,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ b.U x*R^2 by positivity),
    mul_le_mul_of_nonneg_left hu' (sq_nonneg R),mul_nonneg (sq_nonneg R) hp.le]

/-- Poincaré on continuously differentiable square-integrable tests with square-integrable
gradient. Normalizing constants are cleared. This is a consequence of the H¹
assumption in the paper; the application below only uses a linear map. -/
@[expose] def Poincare (m : Measure E) (a : ℝ) : Prop :=
  ∀ (f : E → ℝ) (G : E → E), ContDiff ℝ 1 f → (∀ x, HasGradientAt f (G x) x) →
    Integrable (fun x => b.U x * (f x)^2) m →
    Integrable (fun x => b.U x * ‖G x‖^2) m →
    let c := (∫ x, b.U x*f x ∂m) / (∫ x, b.U x ∂m)
    a*(∫ x, b.U x * (f x-c)^2 ∂m) ≤ (∫ x, b.U x*‖G x‖^2 ∂m)

theorem projected {e : E} (he : ‖e‖ = 1) (hz : 0 < ∫ x, b.U x ∂m) (c : ℝ) :
    Integrable (fun x => b.U x * (⟪e,x⟫-c)) m ∧
    Integrable (fun x => b.U x * (⟪e,x⟫-c)^2) m := by
  have hi : Integrable b.U m := Integrable.of_integral_ne_zero hz.ne'
  have hm : Measurable (fun x => ⟪e,x⟫-c) := by fun_prop
  have h2 : Integrable (fun x => b.U x * (⟪e,x⟫-c)^2) m := by
    apply (((b.second_moment hz).const_mul 2).add (hi.const_mul (2*c^2))).mono'
      (b.measurable.mul (hm.pow_const 2)).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    have hp : 0 ≤ b.U x := (exp_pos _).le
    change ‖b.U x*(⟪e,x⟫-c)^2‖ ≤ 2*(b.U x*‖x‖^2)+2*c^2*b.U x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm e x) 2
    rw [he,one_mul,sq_abs] at hh
    linarith only [mul_le_mul_of_nonneg_left hh hp,mul_nonneg hp (sq_nonneg (⟪e,x⟫+c))]
  refine ⟨?_,h2⟩
  apply (hi.add h2).mono' (b.measurable.mul hm).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖b.U x*(⟪e,x⟫-c)‖ ≤ b.U x + b.U x*(⟪e,x⟫-c)^2
  have hp : 0 ≤ b.U x := (exp_pos _).le
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  have hh : |⟪e,x⟫-c| ≤ 1+(⟪e,x⟫-c)^2 := by
    nlinarith [sq_abs (⟪e,x⟫-c),sq_nonneg (|⟪e,x⟫-c|-1/2)]
  simpa [mul_add] using mul_le_mul_of_nonneg_left hh hp

theorem ordering {a : ℝ} (ha : 0 < a) (hd : 0 < Module.finrank ℝ E)
    (hz : 0 < ∫ x, b.U x ∂m) (hpi : b.Poincare m a) : a ≤ b.β := by
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hd
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hg (y : E) : HasGradientAt (fun z => ⟪e,z⟫) e y := by
    rw [hasGradientAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε hε
    refine Eventually.of_forall fun z => ?_
    rw [inner_sub_right,sub_self,norm_zero]
    positivity
  have hi : Integrable b.U m := Integrable.of_integral_ne_zero hz.ne'
  have hf : Integrable (fun y => b.U y * ⟪e,y⟫^2) m := by
    simpa using (b.projected he hz 0).2
  have hh := hpi _ _ (innerSL ℝ e).contDiff hg hf (by simpa [he] using hi)
  let c := (∫ y, b.U y*⟪e,y⟫ ∂m) / (∫ y, b.U y ∂m)
  obtain ⟨h₁,h₂⟩ := b.projected he hz c
  apply b.gap_le_beta ha _ hz
  exact ⟨e,c,he,h₁,h₂,by simpa [he,c] using hh⟩

end BPS.Blocks
