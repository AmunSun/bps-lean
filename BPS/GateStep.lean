module

public import BPS.Gate

/-! The anchored event kernel, including its censored atom. Truncation depth now counts all events, not just genuine ones. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

noncomputable def jump (γ : ℝ) (W : Reward E) : Reward E :=
  fun t z => ∫⁻ u in Ioo 0 t, a.waitW γ u z * b.renew γ W (t-u) (fly u z) +
    a.miss γ u z * W (t-u) (fly u z)

noncomputable def atom (γ : ℝ) (f : Phase E → ℝ≥0∞) : Reward E :=
  fun t z => a.waitW γ t z * f (fly t z)

noncomputable def stop (γ : ℝ) (f : Phase E → ℝ≥0∞) : ℕ → Reward E
  | 0 => fun _ _ => 0
  | n+1 => a.atom γ f + a.jump γ (stop γ f n)

noncomputable def tail (γ : ℝ) : ℕ → Reward E
  | 0 => fun _ _ => 1
  | n+1 => a.jump γ (tail γ n)

noncomputable def charges (γ : ℝ) (R : Reward E) : ℕ → Reward E
  | 0 => fun _ _ => 0
  | n+1 => R + a.jump γ (charges γ R n)

noncomputable def pay (γ : ℝ) (f : Phase E → ℝ≥0∞) : Reward E :=
  fun t z => ∫⁻ u in Ioo 0 t, a.waitW γ u z * f (fly u z)

noncomputable def rejected (γ : ℝ) : Reward E :=
  fun t z => ∫⁻ u in Ioo 0 t, a.miss γ u z

variable {W H : Reward E} {f : Phase E → ℝ≥0∞}

omit [BorelSpace E] in
theorem wait_joint (γ : ℝ) : Measurable (Function.uncurry (a.waitW γ)) := by
  let f := fun p : ℝ × Phase E => fun t : ℝ => a.upper t p.2
  have hm : Measurable (Function.uncurry f) :=
    a.regular.comp (measurable_snd.prodMk measurable_fst.snd)
  have hx : Measurable (fun p : ℝ × Phase E => ∫ u in (0:ℝ)..p.1, a.upper u p.2) := by
    unfold intervalIntegral
    simp only [← integral_indicator measurableSet_Ioc]
    apply Measurable.sub
    · apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right
      exact (hm.indicator ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst.fst))).stronglyMeasurable
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (hm.indicator ((measurableSet_lt measurable_fst.fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))).stronglyMeasurable
  exact ((measurable_const.mul measurable_fst).add hx).neg.exp.ennreal_ofReal

theorem jump_meas (γ : ℝ) (hw : Measurable (Function.uncurry W)) :
    Measurable (Function.uncurry (a.jump γ W)) := by
  have hm : Measurable (Function.uncurry (fly (E := E))) := by
    unfold Function.uncurry fly
    fun_prop
  have hp : Measurable (fun p : (ℝ × Phase E) × ℝ => (p.2,p.1.2)) := by fun_prop
  have hx := (measurable_fst.fst.sub measurable_snd).prodMk (hm.comp hp)
  have hy := (a.wait_joint γ).comp hp
  apply Time.variable_time _ measurable_fst
  exact (hy.mul ((b.renew_meas γ hw).comp hx)).add
    ((hy.mul (((a.regular.comp hp).sub
      (b.rate_cont.measurable.comp (hm.comp hp))).ennreal_ofReal)).mul (hw.comp hx))

theorem atom_meas (γ : ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (a.atom γ f)) := by
  apply (a.wait_joint γ).mul
  exact hf.comp (show Measurable (Function.uncurry (fly (E := E))) by
    unfold Function.uncurry fly; fun_prop)

theorem stop_meas (γ : ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (Function.uncurry (a.stop γ f n)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (a.atom_meas γ hf).add (a.jump_meas γ ih)

theorem tail_meas (γ : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (a.tail γ n)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact a.jump_meas γ ih

omit [BorelSpace E] in
theorem jump_mono (γ : ℝ) (z : Phase E) (h : ∀ t, 0 ≤ t → W t ≤ H t) :
    a.jump γ W T z ≤ a.jump γ H T z := by
  apply setLIntegral_mono' measurableSet_Ioo
  intro u hu
  have he := h (T-u) (sub_nonneg.mpr hu.2.le)
  exact add_le_add (mul_le_mul_right (add_le_add
    (mul_le_mul_right (lintegral_mono fun _ => he _) _) (mul_le_mul_right (he _) _)) _)
    (mul_le_mul_right (he _) _)

theorem jump_add (γ : ℝ) (hw : Measurable (Function.uncurry W)) :
    a.jump γ (W+H) = a.jump γ W + a.jump γ H := by
  funext t z
  have hm (s : ℝ) (x : E) : Measurable (fun w => W s (x,w)) :=
    hw.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hu := (measurable_const (a := t) |>.sub (measurable_id (α := ℝ))).prodMk
    (show Measurable (fun u => fly u z) by unfold fly; fun_prop)
  have he := ((a.wait_meas γ z).mul ((b.renew_meas γ hw).comp hu)).add
    ((a.miss_meas γ z).mul (hw.comp hu))
  simp only [jump,Pi.add_apply]
  erw [← lintegral_add_left he]
  apply lintegral_congr
  intro u
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,Function.uncurry,renew,lintegral_add_left (hm _ _),mul_add]
  ac_rfl

theorem stop_le_series (γ : ℝ) (hf : Measurable f) (n : ℕ) (ht : 0 ≤ T) (z : Phase E) :
    a.stop γ f n T z ≤ b.series γ f n T z := by
  induction n generalizing T z with
  | zero => exact le_rfl
  | succ n ih =>
    rw [stop,series,Pi.add_apply,Pi.add_apply,atom,
      ← a.peel γ z ht f (b.renew_meas γ (b.series_meas γ hf n))]
    apply add_le_add le_rfl
    apply setLIntegral_mono' measurableSet_Ioo
    intro u hu
    have hx := ih (sub_nonneg.mpr hu.2.le)
    exact add_le_add (mul_le_mul_right (add_le_add
      (mul_le_mul_right (lintegral_mono fun _ => hx _) _) (mul_le_mul_right (hx _) _)) _)
      (mul_le_mul_right ((hx _).trans (b.series_mono γ f n _ _)) _)

end Gate
end BPS.Blocks
