module

public import BPS.Time

/-! True survival along one flight, and removal of a rejected anchor. -/
public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

abbrev Phase (E : Type*) := E × E
abbrev Reward (E : Type*) := ℝ → Phase E → ℝ≥0∞

@[expose] noncomputable def fly (t : ℝ) (z : Phase E) : Phase E := (z.1+t • z.2,z.2)
@[expose] def flipV (z : Phase E) : Phase E := (z.1,-z.2)
@[expose] noncomputable def turn (z : Phase E) : Phase E :=
  (z.1,Geometry.reflect (b.G z.1) z.2)
@[expose] noncomputable def live (γ t : ℝ) (z : Phase E) :=
  exp (-(γ*t + b.integrated z.1 z.2 t))
@[expose] noncomputable def surv (γ t : ℝ) (z : Phase E) := ENNReal.ofReal (b.live γ t z)
@[expose] noncomputable def slopeB (z : Phase E) := b.β*‖z.2‖^2
@[expose] noncomputable def env (t : ℝ) (z : Phase E) :=
  Race.upper (b.signed z) (b.slopeB z) t
@[expose] noncomputable def waitW (γ t : ℝ) (z : Phase E) :=
  ENNReal.ofReal (Race.alive (b.signed z) (b.slopeB z) γ t)
@[expose] noncomputable def miss (γ t : ℝ) (z : Phase E) :=
  b.waitW γ t z * ENNReal.ofReal (b.env t z - b.rate (fly t z))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace D] in
theorem fly_add (u t : ℝ) (z : Phase E) : fly t (fly u z) = fly (u+t) z := by
  simp [fly,add_smul,add_assoc]

omit [MeasurableSpace E] [BorelSpace E] in
theorem rate_cont : Continuous b.rate := by
  have := b.continuous_G
  unfold rate signed
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem live_cont (γ : ℝ) : Continuous (fun p : ℝ × Phase E => b.live γ p.1 p.2) := by
  have := b.rate_cont
  unfold live integrated
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem live_deriv (γ t : ℝ) (z : Phase E) :
    HasDerivAt (fun u => b.live γ u z)
      (-(γ+b.rate (fly t z))*b.live γ t z) t := by
  have hr := b.rate_cont
  have hc : Continuous (fun u : ℝ => b.rate (fly u z)) := by unfold fly; fun_prop
  have hu : HasDerivAt (b.integrated z.1 z.2) (b.rate (fly t z)) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hg : HasDerivAt (fun v : ℝ => γ*v) γ t := by
    simpa using (hasDerivAt_id' t).const_mul γ
  rw [mul_comm]
  exact (hg.add hu).neg.exp

omit [MeasurableSpace E] [BorelSpace E] in
theorem future (γ t u : ℝ) (z : Phase E) :
    b.live γ (t-u) (fly u z) =
      exp (-(γ*t+b.integrated z.1 z.2 t) + (γ*u+b.integrated z.1 z.2 u)) := by
  let f := fun r => b.rate (fly r z)
  have hr := b.rate_cont
  have hf : Continuous f := by unfold f fly; fun_prop
  have he : b.integrated (fly u z).1 (fly u z).2 (t-u) = ∫ r in u..t, f r := by
    change (∫ r in (0:ℝ)..t-u, b.rate (fly r (fly u z))) = _
    simp_rw [fly_add]
    rw [intervalIntegral.integral_comp_add_left f,add_zero,add_sub_cancel]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 u) (hf.intervalIntegrable u t)
  change b.integrated z.1 z.2 u + _ = b.integrated z.1 z.2 t at h
  rw [live,he]
  congr 1
  linarith only [h]

omit [MeasurableSpace E] [BorelSpace E] in
theorem env_ge (z : Phase E) {t : ℝ} (ht : 0 ≤ t) : b.rate (fly t z) ≤ b.env t z := by
  have he := (b.envelope (fly t z) ht).1
  simp only [excess,fly,add_sub_cancel_right] at he
  exact sub_nonneg.mp he

omit [MeasurableSpace E] [BorelSpace E] in
theorem splice (γ : ℝ) (z : Phase E) {t : ℝ} (ht : 0 ≤ t) :
    b.waitW γ t z + (∫⁻ u in Ioo 0 t, b.miss γ u z * b.surv γ (t-u) (fly u z)) =
      b.surv γ t z := by
  let A := Race.alive (b.signed z) (b.slopeB z) γ
  let F := fun u => b.live γ (t-u) (fly u z)
  let g := fun u => A u*(b.env u z-b.rate (fly u z))*F u
  have hr := b.rate_cont
  have hc : Continuous (fun u : ℝ => b.rate (fly u z)) := by unfold fly; fun_prop
  have hF : Continuous F := (b.live_cont γ).comp
    (show Continuous (fun u => (t-u,fly u z)) by unfold fly; fun_prop)
  have hA : Continuous A := Race.continuous _ _ _
  have hg : Continuous g := by unfold g env Race.upper; fun_prop
  have hd (u : ℝ) : HasDerivAt (fun w => A w * F w) (-g u) u := by
    have hu : HasDerivAt (b.integrated z.1 z.2) (b.rate (fly u z)) u :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hv : HasDerivAt (fun w : ℝ => γ*w) γ u := by
      simpa using (hasDerivAt_id' u).const_mul γ
    have hdF : HasDerivAt F (F u * (γ+b.rate (fly u z))) u := by
      simp only [F,b.future]
      exact ((hv.add hu).const_add _).exp
    have hdA : HasDerivAt A (-(γ+b.env u z)*A u) u := Race.derivative _ _ _ _
    convert hdA.mul hdF using 1
    unfold g
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := t) (fun u _ => hd u) (hg.neg.intervalIntegrable _ _)
  have hf0 : F 0 = b.live γ t z := by simp [F,fly]
  have hft : F t = 1 := by simp [F,live,integrated]
  have ha : A 0 = 1 := Race.origin _ _ _
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_of_le ht,hf0,hft,ha] at he
  have hx : A t + (∫ u in Ioc 0 t, g u) = b.live γ t z := by linarith only [he]
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (b.env_ge z hu.1.le))) (exp_pos _).le
  change ENNReal.ofReal (A t) + _ = ENNReal.ofReal (b.live γ t z)
  rw [← hx,ENNReal.ofReal_add (show 0 ≤ A t from (exp_pos _).le) (integral_nonneg_of_ae hn),
    ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hn,
    Time.restrict]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u hu
  simp only [g,ENNReal.ofReal_mul (show 0 ≤ A u from (exp_pos _).le),
    ENNReal.ofReal_mul (mul_nonneg (show 0 ≤ A u from (exp_pos _).le)
      (sub_nonneg.mpr (b.env_ge z hu.1.le)))]
  rfl

end BPS.Blocks
