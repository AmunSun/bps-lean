module

public import BPS.GateStep

/-! Proposition E.7: first-leg mass and compensator estimates, including zero refresh. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

omit [BorelSpace E] in
theorem positive (z : Phase E) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ a.upper t z :=
  (le_max_right _ _).trans (a.dominates z t ht)

omit [BorelSpace E] in
theorem balance (hg : 0 ≤ γ) (ht : 0 ≤ T) (z : Phase E) :
    a.waitW γ T z + (∫⁻ t in Ioo 0 T, a.waitW γ t z *
      (ENNReal.ofReal γ + ENNReal.ofReal (a.upper t z))) = 1 := by
  let f := fun t => a.liveA γ t z * (γ+a.upper t z)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact mul_nonneg (exp_pos _).le (add_nonneg hg (a.positive z h.1.le))
  have hd (t : ℝ) : HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 t := hasDerivAt_const _ _
  obtain ⟨hi,he⟩ := survival_test (γ := γ) (a.along z 0 T) hd continuous_const
  simp only [zero_sub,mul_one,mul_neg] at hi he
  change IntervalIntegrable (-f) volume 0 T at hi
  change (∫ t in (0:ℝ)..T, -f t) = a.liveA γ T z - a.liveA γ 0 z at he
  have hc : IntervalIntegrable f volume 0 T := by simpa using hi.neg
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_of_le ht,
    show a.liveA γ 0 z = 1 by simp [liveA]] at he
  change -(∫ t in Ioc 0 T, f t) = _ at he
  have he' : a.liveA γ T z + (∫ t in Ioc 0 T, f t) = 1 := by linarith
  apply_fun ENNReal.ofReal at he'
  rw [ENNReal.ofReal_one,ENNReal.ofReal_add (show 0 ≤ a.liveA γ T z from (exp_pos _).le)
    (integral_nonneg_of_ae hn),ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hc) hn,Time.restrict] at he'
  refine Eq.trans ?_ he'
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t h
  dsimp only [f]
  rw [ENNReal.ofReal_mul
    (show 0 ≤ a.liveA γ t z from (exp_pos _).le),ENNReal.ofReal_add hg (a.positive z h.1.le)]
  rfl

noncomputable def genuine (b : Blocks E D) (γ : ℝ) (z : Phase E) :=
  ENNReal.ofReal γ + ENNReal.ofReal (b.rate z)

theorem first (γ : ℝ) :
    a.jump γ 1 = a.pay γ (genuine b γ) + a.rejected γ := by
  funext t z
  simp only [jump,Pi.add_apply,pay,rejected,renew,genuine,Pi.one_apply,lintegral_const,
    measure_univ,mul_one]
  exact lintegral_add_right _ (a.miss_meas γ z)

omit [BorelSpace E] in
theorem total (hg : 0 ≤ γ) (ht : 0 ≤ T) (z : Phase E) :
    a.atom γ 1 T z + a.jump γ 1 T z = 1 := by
  simp only [atom,Pi.one_apply,mul_one,jump,renew,lintegral_const,measure_univ]
  refine Eq.trans ?_ (a.balance hg ht z)
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t h
  dsimp only
  rw [miss,← mul_add,add_assoc,← ENNReal.ofReal_add (show 0 ≤ b.rate (fly t z) from le_max_right _ _)
    (sub_nonneg.mpr (a.dominates z t h.1.le)),add_sub_cancel]

theorem complement (hg : 0 ≤ γ) (n : ℕ) (ht : 0 ≤ T) (z : Phase E) :
    a.stop γ 1 n T z + a.tail γ n T z = 1 := by
  induction n generalizing T z with
  | zero => simp [stop,tail]
  | succ n ih =>
    have heq := congrFun (congrFun (a.jump_add (H := a.tail γ n) γ
      (a.stop_meas γ (show Measurable (1 : Phase E → ℝ≥0∞) from measurable_const) n)) T) z
    simp only [Pi.add_apply] at heq
    rw [stop,tail,Pi.add_apply,Pi.add_apply,add_assoc,← heq]
    have he : a.jump γ (a.stop γ 1 n+a.tail γ n) T z = a.jump γ 1 T z := by
      apply le_antisymm
      · exact a.jump_mono γ z (fun t h x => (ih h x).le)
      exact a.jump_mono γ z (fun t h x => (ih h x).ge)
    rw [he,a.total hg ht]

omit [BorelSpace E] in
theorem tail_le (hg : 0 ≤ γ) (n : ℕ) (ht : 0 ≤ T) (z : Phase E) :
    a.tail γ (n+1) T z ≤ a.tail γ n T z := by
  induction n generalizing T z with
  | zero => exact le_add_self.trans_eq (a.total hg ht z)
  | succ n ih =>
    rw [tail,tail]
    exact a.jump_mono γ z (fun _ h x => ih h x)

end Gate
end BPS.Blocks
