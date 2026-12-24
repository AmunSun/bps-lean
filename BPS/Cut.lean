module

public import BPS.PhaseFlow

/-! Cut the true-event expansion at a deterministic time inside a flight. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}


open Weighted

omit [MeasurableSpace E] [BorelSpace E] in
theorem surv_split (γ u v : ℝ) (z : Phase E) :
    b.surv γ (u+v) z = b.surv γ u z * b.surv γ v (fly u z) := by
  have h := b.future γ (u+v) u z
  rw [add_sub_cancel_left] at h
  unfold surv
  rw [h,← ENNReal.ofReal_mul (show 0 ≤ b.live γ u z from (exp_pos _).le),live,live,← exp_add]
  congr 2
  ring

theorem split_time {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo 0 (s+t), f u) =
      (∫⁻ u in Ioo 0 s, f u) + ∫⁻ v in Ioo 0 t, f (s+v) := by
  have hr := Time.shift s (s+t) f
  rw [add_sub_cancel_left] at hr
  have he : volume.restrict (Ioo s (s+t)) = volume.restrict (Ioc s (s+t)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hr,he,← Time.restrict,← Time.restrict,← lintegral_union measurableSet_Ioc
    (Ioc_disjoint_Ioc_of_le le_rfl),Ioc_union_Ioc_eq_Ioc hs (le_add_of_nonneg_right ht)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem res_cut {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (γ : ℝ)
    (f : Phase E → ℝ≥0∞) (H : Reward E) (z : Phase E) :
    b.res γ f H (s+t) z =
      b.res γ (b.res γ f H t) (fun u => H (u+t)) s z := by
  unfold res free source
  dsimp only
  rw [split_time hs ht,b.surv_split γ s t z,fly_add,mul_add,← mul_assoc,
    ← lintegral_const_mul' _ _ (show b.surv γ s z ≠ ∞ from ENNReal.ofReal_ne_top)]
  simp_rw [fly_add,b.surv_split γ s _ z,add_sub_add_left_eq_sub,← mul_assoc]
  simp_rw [show ∀ u, s+t-u = s-u+t by intros; ring]
  ac_rfl

@[expose] noncomputable def kernel (γ : ℝ) (f : Phase E → ℝ≥0∞) : Reward E :=
  fun t z => ⨆ n, b.series γ f n t z

variable {f : Phase E → ℝ≥0∞}

theorem kernel_meas (γ : ℝ) (hf : Measurable f) (t : ℝ) :
    Measurable (b.kernel γ f t) :=
  Measurable.iSup fun n => (b.series_meas γ hf n).comp (measurable_const.prodMk measurable_id)

omit [BorelSpace E] in
theorem series_cut {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (γ : ℝ)
    (f : Phase E → ℝ≥0∞) (n : ℕ) (z : Phase E) :
    b.series γ f n (s+t) z ≤ b.series γ (b.kernel γ f t) n s z := by
  induction n generalizing s z with
  | zero => exact le_rfl
  | succ n ih =>
    rw [series,series,b.res_cut hs ht]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (le_iSup (fun k => b.series γ f k t (fly s z)) (n+1)) bot_le
    apply setLIntegral_mono' measurableSet_Ioo
    intro u hu
    have hv := ih (sub_nonneg.mpr hu.2.le)
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (lintegral_mono fun _ => hv _) bot_le)
      (mul_le_mul_of_nonneg_left (hv _) bot_le)) bot_le

theorem kernel_mass [IsProbabilityMeasure (law volume b.U)]
    (hg : 0 < γ) (ht : 0 ≤ T) (hf : Measurable f) (hi : (∫⁻ z, f z ∂b.phaseLaw) ≠ ∞) :
    (∫⁻ z, b.kernel γ f T z ∂b.phaseLaw) ≤ ∫⁻ z, f z ∂b.phaseLaw := by
  have hm (n) : Measurable (b.series γ f n T) :=
    (b.series_meas γ hf n).comp (measurable_const.prodMk measurable_id)
  have hn : Monotone (fun n => b.series γ f n T) :=
    monotone_nat_of_le_succ fun n => b.series_mono γ f n T
  unfold kernel
  rw [lintegral_iSup hm hn]
  exact iSup_le fun n => (b.series_bound hg ht hf hi n).1

omit [BorelSpace E] in
theorem kernel_cut {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (γ : ℝ)
    (f : Phase E → ℝ≥0∞) (z : Phase E) :
    b.kernel γ f (s+t) z ≤ b.kernel γ (b.kernel γ f t) s z :=
  iSup_le fun n => (b.series_cut hs ht γ f n z).trans (le_iSup (fun k => b.series γ (b.kernel γ f t) k s z) n)

end BPS.Blocks
