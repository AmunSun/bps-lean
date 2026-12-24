module

public import BPS.Semigroup

/-! A comparison on true-event depth, valid also for unbounded bounce rates. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}


open Weighted
/-- Test data before introducing any simulated process. D is differentiation
along a straight flight, L also includes refreshment and reflection. -/
structure Probe (b : Blocks E D) (γ B C : ℝ) (φ D₀ L : Phase E → ℝ) : Prop where
  cont : Continuous φ
  drift : Continuous D₀
  gen : Continuous L
  bound : ∀ z, |φ z| ≤ B
  cost : ∀ z, |L z| ≤ C
  along : ∀ z t, HasDerivAt (fun u => φ (fly u z)) (D₀ (fly t z)) t
  formula : ∀ z, L z = D₀ z +
    γ * ((∫ w, φ (z.1,w) ∂stdGaussian E) - φ z) + b.rate z * (φ (b.turn z) - φ z)

variable {b} {B C : ℝ} {φ D₀ L : Phase E → ℝ} (p : b.Probe γ B C φ D₀ L)
include p

omit [BorelSpace E] in
theorem Probe.neg : b.Probe γ B C (-φ) (-D₀) (-L) := by
  refine ⟨p.cont.neg,p.drift.neg,p.gen.neg,?_,?_,fun z t => (p.along z t).neg,?_⟩
  · simpa using p.bound
  · simpa using p.cost
  intro z
  simp only [Pi.neg_apply,integral_neg,p.formula z]
  ring

omit [BorelSpace E] in
theorem Probe.pos (z : Phase E) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ B + φ z + C*s :=
  add_nonneg (by linarith [(abs_le.mp (p.bound z)).1])
    (mul_nonneg ((abs_nonneg _).trans (p.cost z)) hs)

theorem Probe.section_int (x : E) : Integrable (fun w => φ (x,w)) (stdGaussian E) :=
  (integrable_const B).mono'
    (p.cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun w => p.bound (x,w))

@[expose] noncomputable def upperTest (B C : ℝ) (φ : Phase E → ℝ) : Reward E :=
  fun t z => ENNReal.ofReal (B + φ z + C*t)

@[expose] noncomputable def jumpMajor (b : Blocks E D) (γ B C : ℝ)
    (φ D₀ L : Phase E → ℝ) (s : ℝ) (z : Phase E) :=
  L z - D₀ z + (γ + b.rate z) * (B + φ z + C*s)

theorem Probe.jump (hg : 0 < γ) {s : ℝ} (hs : 0 ≤ s) (z : Phase E) :
    0 ≤ b.jumpMajor γ B C φ D₀ L s z ∧
    b.renew γ (upperTest B C φ) s z = ENNReal.ofReal (b.jumpMajor γ B C φ D₀ L s z) := by
  have hj : Integrable (fun w => B + φ (z.1,w)) (stdGaussian E) :=
    (integrable_const B).add (p.section_int z.1)
  have hi : Integrable (fun w => B + φ (z.1,w) + C*s) (stdGaussian E) :=
    hj.add (integrable_const (C*s))
  have hn : 0 ≤ᵐ[stdGaussian E] (fun w => B + φ (z.1,w) + C*s) :=
    ae_of_all _ fun w => p.pos _ hs
  have hr : 0 ≤ b.rate z := le_max_right _ _
  have he : b.jumpMajor γ B C φ D₀ L s z =
      γ * (∫ w, B + φ (z.1,w) + C*s ∂stdGaussian E) +
      b.rate z * (B + φ (b.turn z) + C*s) := by
    rw [jumpMajor,p.formula,integral_add hj
      (integrable_const (C*s)),integral_add (integrable_const B) (p.section_int z.1)]
    simp only [integral_const,probReal_univ,one_smul]
    ring
  have h₁ := mul_nonneg hg.le (integral_nonneg_of_ae hn)
  have h₂ := mul_nonneg hr (p.pos (b.turn z) hs)
  rw [he,ENNReal.ofReal_add h₁ h₂,ENNReal.ofReal_mul hg.le,ENNReal.ofReal_mul hr,
    ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ⟨add_nonneg h₁ h₂,rfl⟩


/-- One exact comparison step. The extra integral is nonpositive and gives
the correct first variation, even at a zero of the gradient. -/
@[expose] noncomputable def defect (b : Blocks E D) (γ C : ℝ) (L : Phase E → ℝ)
    (z : Phase E) (t : ℝ) :=
  C*t + ∫ u in (0:ℝ)..t, b.live γ u z * (L (fly u z) - C)

omit [BorelSpace E] in
theorem Probe.defect_cont (z : Phase E) :
    Continuous (fun u => b.live γ u z * (L (fly u z) - C)) :=
  ((b.live_cont γ).comp (continuous_id.prodMk continuous_const)).mul
    ((p.gen.comp (show Continuous (fun u => fly u z) by unfold fly; fun_prop)).sub continuous_const)

omit [BorelSpace E] in
theorem Probe.defect_le (ht : 0 ≤ T) (z : Phase E) :
    b.defect γ C L z T ≤ C*T := by
  rw [defect,intervalIntegral.integral_of_le ht]
  exact add_le_of_nonpos_right (integral_nonpos_of_ae (ae_of_all _ fun u =>
    mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (sub_nonpos.mpr ((le_abs_self _).trans (p.cost _)))))

omit [BorelSpace E] in
theorem Probe.defect_deriv (z : Phase E) : HasDerivAt (b.defect γ C L z) (L z) 0 := by
  have hc := p.defect_cont z
  have hh := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 0)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert ((hasDerivAt_id' (0:ℝ)).const_mul C).add hh using 1
  · rfl
  simp [live,integrated,fly]

theorem Probe.major_step (hg : 0 < γ) (ht : 0 ≤ T) (z : Phase E) :
    let M := upperTest B C φ
    let r := B + φ z + b.defect γ C L z T
    0 ≤ r ∧ b.res γ (M 0) (b.renew γ M) T z = ENNReal.ofReal r := by
  let F (u : ℝ) := b.live γ u z * (B + φ (fly u z) + C*(T-u))
  let H (u : ℝ) := b.live γ u z * b.jumpMajor γ B C φ D₀ L (T-u) (fly u z)
  have hu : Continuous H := by
    have h := b.rate_cont
    have hd := p.drift
    have hl := p.gen
    have hp := p.cont
    have hv : Continuous (fun u => b.live γ u z) :=
      (b.live_cont γ).comp (continuous_id.prodMk continuous_const)
    unfold H jumpMajor fly
    fun_prop
  have hd (u : ℝ) : HasDerivAt F (b.live γ u z * (L (fly u z) - C) - H u) u := by
    have hu' := ((p.along z u).const_add B).add
      (((hasDerivAt_id' u).const_sub T).const_mul C)
    convert (b.live_deriv γ u z).mul hu' using 1
    simp only [H,jumpMajor,Pi.add_apply]
    ring

  have hc := (p.defect_cont z).intervalIntegrable (μ := volume) 0 T
  have hi := hu.intervalIntegrable (μ := volume) 0 T
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.sub hi)
  rw [intervalIntegral.integral_sub hc hi,intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht,show F 0 = B + φ z + C*T by simp [F,live,integrated,fly]] at he
  have hx : B + φ z + b.defect γ C L z T = F T + ∫ u in Ioc 0 T, H u := by
    rw [defect,intervalIntegral.integral_of_le ht]
    linarith only [he]
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
    exact mul_nonneg (exp_pos _).le (p.jump hg (sub_nonneg.mpr h.2) _).1
  have hf : 0 ≤ F T := mul_nonneg (exp_pos _).le (p.pos _ (sub_nonneg.mpr le_rfl))
  dsimp only
  rw [hx]
  refine ⟨add_nonneg hf (integral_nonneg_of_ae hn),?_⟩
  rw [ENNReal.ofReal_add hf (integral_nonneg_of_ae hn),
    ofReal_integral_eq_lintegral_ofReal (hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hn,
    Time.restrict,res,source]
  congr 1
  · unfold F free upperTest surv
    rw [sub_self,ENNReal.ofReal_mul (show 0 ≤ b.live γ T z from (exp_pos _).le)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u h
  dsimp only [H,surv]
  rw [(p.jump hg (sub_nonneg.mpr h.2.le) _).2,
    ENNReal.ofReal_mul (show 0 ≤ b.live γ u z from (exp_pos _).le)]


theorem Probe.major_depth (hg : 0 < γ) (ht : 0 ≤ T) (z : Phase E) (n : ℕ) :
    b.series γ (upperTest B C φ 0) n T z ≤
      ENNReal.ofReal (B + φ z + b.defect γ C L z T) := by
  induction n generalizing T z with
  | zero => exact bot_le
  | succ n ih =>
    rw [series,← (p.major_step hg ht z).2]
    apply add_le_add le_rfl
    apply setLIntegral_mono' measurableSet_Ioo
    intro u hu
    have ht' := sub_nonneg.mpr hu.2.le
    have h (y : Phase E) : b.series γ (upperTest B C φ 0) n (T-u) y ≤
        upperTest B C φ (T-u) y :=
      (ih ht' y).trans (ENNReal.ofReal_le_ofReal (add_le_add_right (p.defect_le ht' y) _))
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (lintegral_mono fun _ => h _) bot_le)
      (mul_le_mul_of_nonneg_left (h _) bot_le)) bot_le

theorem Probe.major_kernel (hg : 0 < γ) (ht : 0 ≤ T) (z : Phase E) :
    b.kernel γ (upperTest B C φ 0) T z ≤
      ENNReal.ofReal (B + φ z + b.defect γ C L z T) :=
  iSup_le (p.major_depth hg ht z)

end BPS.Blocks
