module

public import BPS.RateIntegral
public import BPS.Marked

/-! Proposition E.7. First-event law with a fresh upper clock at each anchor.
The argument factors through the true-event resolvent; no lower bound
on the refresh rate is used. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}

/-- A measurable simulable upper rate, indexed by the *excess* slope. -/
structure Gate (b : Blocks E D) (ρ : ℝ) where
  upper : ℝ → Phase E → ℝ
  regular : Measurable (Function.uncurry upper)
  along : ∀ z s t, IntervalIntegrable (fun u => upper u z) volume s t
  dominates : ∀ z t, 0 ≤ t → b.rate (fly t z) ≤ upper t z
  slack : ∀ z t, 0 ≤ t → upper t z - b.rate (fly t z) ≤ ρ*‖z.2‖^2*t

namespace Gate
variable (a : Gate b ρ)

noncomputable def liveA (γ t : ℝ) (z : Phase E) :=
  exp (-(γ*t + ∫ u in (0:ℝ)..t, a.upper u z))
noncomputable def waitW (γ t : ℝ) (z : Phase E) := ENNReal.ofReal (a.liveA γ t z)
noncomputable def miss (γ t : ℝ) (z : Phase E) :=
  a.waitW γ t z * ENNReal.ofReal (a.upper t z - b.rate (fly t z))

omit [BorelSpace E] in
theorem survival (γ : ℝ) (z : Phase E) : Continuous (fun t => a.liveA γ t z) :=
  ((continuous_const.mul continuous_id).add
    (intervalIntegral.continuous_primitive (a.along z) 0)).neg.rexp

omit [BorelSpace E] in
theorem marked (z : Phase E) {u : ℝ} (hu : 0 ≤ u) (y r : ℝ≥0∞) :
    ENNReal.ofReal (a.upper u z) *
      (∫⁻ w, if w*a.upper u z < b.rate (fly u z) then y else r ∂Stream.uniform) =
    ENNReal.ofReal (b.rate (fly u z))*y +
      ENNReal.ofReal (a.upper u z - b.rate (fly u z))*r :=
  Race.coin (le_max_right _ _) (a.dominates z u hu) _ _

omit [BorelSpace E] in
theorem splice (γ : ℝ) (z : Phase E) {t : ℝ} (ht : 0 ≤ t) :
    a.waitW γ t z + (∫⁻ u in Ioo 0 t, a.miss γ u z * b.surv γ (t-u) (fly u z)) =
      b.surv γ t z := by
  let A := fun t => a.liveA γ t z
  let F := fun u => b.live γ (t-u) (fly u z)
  let g := fun u => A u*(a.upper u z-b.rate (fly u z))*F u
  have hr := b.rate_cont
  have hc : Continuous (fun u : ℝ => b.rate (fly u z)) := by unfold fly; fun_prop
  have hF : Continuous F := (b.live_cont γ).comp
    (show Continuous (fun u => (t-u,fly u z)) by unfold fly; fun_prop)
  have hdF (u : ℝ) : HasDerivAt F (F u * (γ+b.rate (fly u z))) u := by
    have hu : HasDerivAt (b.integrated z.1 z.2) (b.rate (fly u z)) u :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hv : HasDerivAt (fun w : ℝ => γ*w) γ u := by
      simpa using (hasDerivAt_id' u).const_mul γ
    simp only [F,b.future]
    exact ((hv.add hu).const_add _).exp
  have h := survival_test (γ := γ) (a.along z 0 t) hdF (hF.mul (continuous_const.add hc))
  have hj : (fun u => A u * (F u * (γ+b.rate (fly u z)) - (γ+a.upper u z)*F u)) =
      fun u => -g u := by funext u; unfold g; ring
  dsimp only at h
  obtain ⟨hg,he⟩ := h
  simp only [A,liveA] at hj
  rw [hj] at hg he
  have hgi : IntervalIntegrable g volume 0 t := by change IntervalIntegrable (-g) volume 0 t at hg; simpa using hg.neg
  change (∫ u in (0:ℝ)..t, -g u) = A t * F t - A 0 * F 0 at he
  have hf0 : F 0 = b.live γ t z := by simp [F,fly]
  have hft : F t = 1 := by simp [F,live,integrated]
  have ha : A 0 = 1 := by simp [A,liveA]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_of_le ht,hf0,hft,ha] at he
  have hx : A t + (∫ u in Ioc 0 t, g u) = b.live γ t z := by linarith only [he]
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (a.dominates z u hu.1.le))) (exp_pos _).le
  change ENNReal.ofReal (A t) + _ = ENNReal.ofReal (b.live γ t z)
  rw [← hx,ENNReal.ofReal_add (show 0 ≤ A t from (exp_pos _).le) (integral_nonneg_of_ae hn),
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hgi) hn,
    Time.restrict]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u hu
  simp only [g,ENNReal.ofReal_mul (show 0 ≤ A u from (exp_pos _).le),
    ENNReal.ofReal_mul (mul_nonneg (show 0 ≤ A u from (exp_pos _).le)
      (sub_nonneg.mpr (a.dominates z u hu.1.le)))]
  rfl

omit [BorelSpace E] in
theorem wait_meas (γ : ℝ) (z : Phase E) : Measurable (fun u => a.waitW γ u z) :=
  (a.survival γ z).measurable.ennreal_ofReal

theorem miss_meas (γ : ℝ) (z : Phase E) : Measurable (fun u => a.miss γ u z) := by
  have hr := b.rate_cont
  apply (a.wait_meas γ z).mul
  apply Measurable.ennreal_ofReal
  exact (a.regular.comp (measurable_id.prodMk measurable_const)).sub
    (hr.measurable.comp (show Measurable (fun t => fly t z) by unfold fly; fun_prop))

theorem splice_mul (γ : ℝ) (z : Phase E) (ht : 0 ≤ T) (c : ℝ≥0∞) :
    a.waitW γ T z * c +
      (∫⁻ u in Ioo 0 T, a.miss γ u z * (b.surv γ (T-u) (fly u z)*c)) =
      b.surv γ T z * c := by
  have hm : Measurable (fun u => a.miss γ u z * b.surv γ (T-u) (fly u z)) :=
    (a.miss_meas γ z).mul ((b.surv_meas γ).comp
      (show Measurable (fun u => (T-u,fly u z)) by unfold fly; fun_prop))
  simp_rw [← mul_assoc]
  rw [lintegral_mul_const _ hm,← add_mul,a.splice γ z ht]

theorem splice_source (γ : ℝ) (z : Phase E) (T : ℝ) {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ u in Ioo 0 T, a.waitW γ u z * F u) +
    (∫⁻ u in Ioo 0 T, a.miss γ u z *
      ∫⁻ v in Ioo 0 (T-u), b.surv γ v (fly u z) * F (u+v)) =
    ∫⁻ t in Ioo 0 T, b.surv γ t z * F t := by
  let K := fun u v => a.miss γ u z * (b.surv γ v (fly u z) * F (u+v))
  have hk : Measurable (Function.uncurry K) :=
    ((a.miss_meas γ z).comp measurable_fst).mul
      (((b.surv_meas γ).comp (show Measurable (fun p : ℝ × ℝ => (p.2,fly p.1 z)) by
        unfold fly; fun_prop)).mul (hf.comp (measurable_fst.add measurable_snd)))
  have hn (u) : a.miss γ u z ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  simp_rw [← lintegral_const_mul' _ _ (hn _)]
  rw [Time.triangle T K hk,← lintegral_add_left (f := fun u => a.waitW γ u z * F u) ((a.wait_meas γ z).mul hf)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [K,add_sub_cancel]
  exact a.splice_mul γ z ht.1.le (F t)

theorem peel (γ : ℝ) (z : Phase E) (ht : 0 ≤ T) (f : Phase E → ℝ≥0∞)
    {H : Reward E} (hh : Measurable (Function.uncurry H)) :
    a.waitW γ T z * f (fly T z) +
      (∫⁻ u in Ioo 0 T, a.waitW γ u z * H (T-u) (fly u z) +
        a.miss γ u z * b.res γ f H (T-u) (fly u z)) =
      b.res γ f H T z := by
  have hm : Measurable (fun u => H (T-u) (fly u z)) :=
    hh.comp (show Measurable (fun u => (T-u,fly u z)) by unfold fly; fun_prop)
  have hc : Measurable (fun u => a.miss γ u z * (b.surv γ (T-u) (fly u z) * f (fly T z))) :=
    (a.miss_meas γ z).mul (((b.surv_meas γ).comp
      (show Measurable (fun u => (T-u,fly u z)) by unfold fly; fun_prop)).mul measurable_const)
  unfold res free source
  simp_rw [fly_add,add_sub_cancel,sub_sub,mul_add]
  rw [lintegral_add_left (f := fun u => a.waitW γ u z * H (T-u) (fly u z))
    ((a.wait_meas γ z).mul hm),lintegral_add_left hc,
    add_left_comm (∫⁻ u in Ioo 0 T, a.waitW γ u z * H (T-u) (fly u z)),
    ← add_assoc,a.splice_mul γ z ht,a.splice_source γ z T hm]

end Gate
end BPS.Blocks
