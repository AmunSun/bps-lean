module

public import BPS.PropositionE7

/-! The unthinned clock and the renewal series, also at zero refresh. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

noncomputable def direct (b : Blocks E D) : Gate b 0 where
  upper t z := b.rate (fly t z)
  regular := by
    have := b.rate_cont
    apply Continuous.measurable
    unfold Function.uncurry fly
    fun_prop
  along z s t := by
    apply Continuous.intervalIntegrable
    have := b.rate_cont
    unfold fly
    fun_prop
  dominates _ _ _ := le_rfl
  slack _ _ _ := by simp

theorem direct_stop (b : Blocks E D) (γ : ℝ) (f : Phase E → ℝ≥0∞) (n : ℕ) :
    (direct b).stop γ f n = b.series γ f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stop,series,ih]
    funext t z
    simp only [Pi.add_apply,atom,jump,miss,direct,sub_self,ENNReal.ofReal_zero,
      mul_zero,zero_mul,add_zero]
    rfl

theorem direct_law (μ : Measure (Phase E)) (γ T : ℝ) {A : Set (Phase E)} (hA : MeasurableSet A) :
    ((direct b).trial μ γ T).map Prod.fst A =
    ∫⁻ z, b.kernel γ (A.indicator 1) T z ∂μ := by
  have hf : Measurable (A.indicator (1 : Phase E → ℝ≥0∞)) := measurable_one.indicator hA
  have hm (n) : Measurable (b.series γ (A.indicator 1) n T) :=
    (b.series_meas γ hf n).comp (measurable_const.prodMk measurable_id)
  have hn : Monotone (fun n => b.series γ (A.indicator 1) n T) :=
    monotone_nat_of_le_succ fun n => b.series_mono γ _ n T
  unfold kernel
  rw [trial_map _ μ γ T hA,ENNReal.tsum_eq_iSup_nat,lintegral_iSup hm hn]
  simp_rw [returned _ μ γ T hA,direct_stop]

theorem equivalent (μ : Measure (Phase E)) (γ : ℝ) (ht : 0 ≤ T)
    [IsProbabilityMeasure (a.trial μ γ T)]
    [IsProbabilityMeasure ((direct b).trial μ γ T)] :
    (a.trial μ γ T).map Prod.fst = ((direct b).trial μ γ T).map Prod.fst := by
  apply Measure.eq_of_le_of_isProbabilityMeasure
  exact Measure.le_iff.mpr fun A hA => (a.domination μ γ ht hA).trans_eq
    (direct_law μ γ T hA).symm

theorem speed_budget (b : Blocks E D) (ρ : ℝ) (n : ℕ) (ht : 0 ≤ T) (z : Phase E) :
    b.series 0 (budget ρ) n T z ≤ budget ρ z := by
  induction n generalizing T z with
  | zero => exact bot_le
  | succ n ih =>
    have h := (direct b).total (γ := 0) le_rfl ht z
    simp only [atom,jump,miss,direct,sub_self,Pi.one_apply,renew,ENNReal.ofReal_zero,
      mul_zero,zero_mul,zero_add,mul_one,add_zero] at h
    change b.surv 0 T z + (∫⁻ u in Ioo 0 T,
      b.surv 0 u z * ENNReal.ofReal (b.rate (fly u z))) = 1 at h
    rw [series,res,source,free]
    conv => rhs; rw [← one_mul (budget ρ z),← h,add_mul,← lintegral_mul_const' _
      _ (show budget ρ z ≠ ∞ from ENNReal.ofReal_ne_top)]
    apply add_le_add le_rfl
    apply setLIntegral_mono' measurableSet_Ioo
    intro u hu
    simp only [renew,ENNReal.ofReal_zero,zero_mul,zero_add,mul_assoc]
    apply mul_le_mul_right _ _
    apply mul_le_mul_right _ _
    refine (ih (sub_nonneg.mpr hu.2.le) _).trans_eq ?_
    simp [budget,turn,fly,Geometry.speed]

omit [MeasurableSpace E] [BorelSpace E] in
theorem unrefreshed_surv (b : Blocks E D) (t : ℝ) (z : Phase E) :
    b.surv 0 t z = ENNReal.ofReal (exp t) * b.surv 1 t z := by
  unfold surv live
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

omit [BorelSpace E] in
theorem unrefreshed (b : Blocks E D) (f : Phase E → ℝ≥0∞) (n : ℕ) (T : ℝ) (z : Phase E) :
    b.series 0 f n T z ≤ ENNReal.ofReal (exp T) * b.series 1 f n T z := by
  induction n generalizing T z with
  | zero => simp [series]
  | succ n ih =>
    rw [series,series,res,res,free,free,unrefreshed_surv,mul_add,mul_assoc]
    apply add_le_add le_rfl
    rw [source,source,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro u
    simp only [renew,ENNReal.ofReal_zero,zero_mul,zero_add,unrefreshed_surv]
    refine (mul_le_mul_right (mul_le_mul_right (ih (T-u) (b.turn (fly u z))) _) _).trans ?_
    refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right le_add_self _) _)
    have h : ENNReal.ofReal (exp u) * ENNReal.ofReal (exp (T-u)) = ENNReal.ofReal (exp T) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,add_sub_cancel]
    apply le_of_eq
    conv => rhs; rw [← h]
    ac_rfl

end Gate
end BPS.Blocks
