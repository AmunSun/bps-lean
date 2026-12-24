module

public import BPS.Survival

/-! The true-event renewal expansion. Depth counts refreshes and accepted bounces only. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

@[expose] noncomputable def free (γ : ℝ) (f : Phase E → ℝ≥0∞) : Reward E :=
  fun t z => b.surv γ t z * f (fly t z)

@[expose] noncomputable def source (γ : ℝ) (H : Reward E) : Reward E :=
  fun t z => ∫⁻ u in Ioo 0 t, b.surv γ u z * H (t-u) (fly u z)

@[expose] noncomputable def res (γ : ℝ) (f : Phase E → ℝ≥0∞) (H : Reward E) : Reward E :=
  fun t z => b.free γ f t z + b.source γ H t z

@[expose] noncomputable def renew (γ : ℝ) (W : Reward E) : Reward E :=
  fun t z => ENNReal.ofReal γ * (∫⁻ w, W t (z.1,w) ∂stdGaussian E) +
    ENNReal.ofReal (b.rate z) * W t (b.turn z)

@[expose] noncomputable def series (γ : ℝ) (f : Phase E → ℝ≥0∞) : ℕ → Reward E
  | 0 => fun _ _ => 0
  | n+1 => b.res γ f (b.renew γ (series γ f n))

variable {f : Phase E → ℝ≥0∞} {H : Reward E}

theorem surv_meas (γ : ℝ) : Measurable (Function.uncurry (b.surv γ)) :=
  (b.live_cont γ).measurable.ennreal_ofReal

theorem turn_meas : Measurable b.turn := by
  have := b.continuous_G
  unfold turn Geometry.reflect
  fun_prop

theorem renew_meas (γ : ℝ) (h : Measurable (Function.uncurry H)) :
    Measurable (Function.uncurry (b.renew γ H)) := by
  apply Measurable.add
  · apply Measurable.mul measurable_const
    apply Measurable.lintegral_prod_right
    exact h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  exact (b.rate_cont.measurable.ennreal_ofReal.comp measurable_snd).mul
    (h.comp (measurable_fst.prodMk (b.turn_meas.comp measurable_snd)))

theorem res_meas (γ : ℝ) (hf : Measurable f) (h : Measurable (Function.uncurry H)) :
    Measurable (Function.uncurry (b.res γ f H)) := by
  have hm : Measurable (Function.uncurry (fly (E := E))) := by
    unfold Function.uncurry fly
    fun_prop
  apply Measurable.add ((b.surv_meas γ).mul (hf.comp hm))
  apply Time.variable_time _ measurable_fst
  have hp : Measurable (fun p : (ℝ × Phase E) × ℝ => (p.2,p.1.2)) := by fun_prop
  exact ((b.surv_meas γ).comp hp).mul
    (h.comp ((measurable_fst.fst.sub measurable_snd).prodMk (hm.comp hp)))

theorem series_meas (γ : ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (Function.uncurry (b.series γ f n)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact b.res_meas γ hf (b.renew_meas γ ih)

omit [BorelSpace E] in
theorem series_mono (γ : ℝ) (f : Phase E → ℝ≥0∞) (n : ℕ) :
    b.series γ f n ≤ b.series γ f (n+1) := by
  induction n with
  | zero => exact fun _ _ => bot_le
  | succ n ih =>
    intro t z
    change b.res γ f (b.renew γ (b.series γ f n)) t z ≤
      b.res γ f (b.renew γ (b.series γ f (n+1))) t z
    unfold res source renew
    apply add_le_add le_rfl
    apply lintegral_mono
    intro u
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (lintegral_mono fun w => ih (t-u) ((fly u z).1,w)) bot_le)
      (mul_le_mul_of_nonneg_left (ih _ _) bot_le)) bot_le

omit [MeasurableSpace E] [BorelSpace E] in
theorem wait_meas (γ : ℝ) (z : Phase E) : Measurable (fun u => b.waitW γ u z) :=
  (Race.continuous _ _ _).measurable.ennreal_ofReal

omit [MeasurableSpace E] [BorelSpace E] in
theorem miss_meas (γ : ℝ) (z : Phase E) : Measurable (fun u => b.miss γ u z) := by
  have hr := b.rate_cont
  apply (b.wait_meas γ z).mul
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  unfold env Race.upper fly
  fun_prop

theorem splice_mul (γ : ℝ) (z : Phase E) (ht : 0 ≤ T) (c : ℝ≥0∞) :
    b.waitW γ T z * c +
      (∫⁻ u in Ioo 0 T, b.miss γ u z * (b.surv γ (T-u) (fly u z)*c)) =
      b.surv γ T z * c := by
  have hm : Measurable (fun u => b.miss γ u z * b.surv γ (T-u) (fly u z)) :=
    (b.miss_meas γ z).mul ((b.surv_meas γ).comp
      (show Measurable (fun u => (T-u,fly u z)) by unfold fly; fun_prop))
  simp_rw [← mul_assoc]
  rw [lintegral_mul_const _ hm,← add_mul,b.splice γ z ht]

theorem splice_source (γ : ℝ) (z : Phase E) (T : ℝ) {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ u in Ioo 0 T, b.waitW γ u z * F u) +
    (∫⁻ u in Ioo 0 T, b.miss γ u z *
      ∫⁻ v in Ioo 0 (T-u), b.surv γ v (fly u z) * F (u+v)) =
    ∫⁻ t in Ioo 0 T, b.surv γ t z * F t := by
  let K := fun u v => b.miss γ u z * (b.surv γ v (fly u z) * F (u+v))
  have hk : Measurable (Function.uncurry K) :=
    ((b.miss_meas γ z).comp measurable_fst).mul
      (((b.surv_meas γ).comp (show Measurable (fun p : ℝ × ℝ => (p.2,fly p.1 z)) by
        unfold fly; fun_prop)).mul (hf.comp (measurable_fst.add measurable_snd)))
  have hn (u) : b.miss γ u z ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  simp_rw [← lintegral_const_mul' _ _ (hn _)]
  rw [Time.triangle T K hk,← lintegral_add_left (f := fun u => b.waitW γ u z * F u) ((b.wait_meas γ z).mul hf)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [K,add_sub_cancel]
  exact b.splice_mul γ z ht.1.le (F t)

theorem peel (γ : ℝ) (z : Phase E) (ht : 0 ≤ T) (f : Phase E → ℝ≥0∞)
    {H : Reward E} (hh : Measurable (Function.uncurry H)) :
    b.waitW γ T z * f (fly T z) +
      (∫⁻ u in Ioo 0 T, b.waitW γ u z * H (T-u) (fly u z) +
        b.miss γ u z * b.res γ f H (T-u) (fly u z)) =
      b.res γ f H T z := by
  have hm : Measurable (fun u => H (T-u) (fly u z)) :=
    hh.comp (show Measurable (fun u => (T-u,fly u z)) by unfold fly; fun_prop)
  have hc : Measurable (fun u => b.miss γ u z * (b.surv γ (T-u) (fly u z) * f (fly T z))) :=
    (b.miss_meas γ z).mul (((b.surv_meas γ).comp
      (show Measurable (fun u => (T-u,fly u z)) by unfold fly; fun_prop)).mul measurable_const)
  unfold res free source
  simp_rw [fly_add,add_sub_cancel,sub_sub,mul_add]
  rw [lintegral_add_left (f := fun u => b.waitW γ u z * H (T-u) (fly u z))
    ((b.wait_meas γ z).mul hm),lintegral_add_left hc,
    add_left_comm (∫⁻ u in Ioo 0 T, b.waitW γ u z * H (T-u) (fly u z)),
    ← add_assoc,b.splice_mul γ z ht,b.splice_source γ z T hm]

end BPS.Blocks
