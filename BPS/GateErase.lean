module

public import BPS.GateE7

/-! Erasing rejected candidates up to the first genuine jump, pointwise at every anchor. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

/-- Truncate at the nth candidate. H pays at a true event, as a function of
remaining time and the incoming phase; f pays at censoring. -/
noncomputable def untilTrue (γ : ℝ) (f : Phase E → ℝ≥0∞) (H : Reward E) : ℕ → Reward E
  | 0 => fun _ _ => 0
  | n+1 => fun t z => a.atom γ f t z +
    ∫⁻ u in Ioo 0 t, a.waitW γ u z * H (t-u) (fly u z) +
      a.miss γ u z * untilTrue γ f H n (t-u) (fly u z)

variable {H : Reward E} {f : Phase E → ℝ≥0∞}

theorem res_bound (hg : 0 ≤ γ) (ht : 0 ≤ T) (hf : f ≤ 1)
    (hh : ∀ t, H t ≤ genuine b γ) (z : Phase E) : b.res γ f H T z ≤ 1 := by
  have h := (direct b).total hg ht z
  simp only [atom,jump,miss,direct,sub_self,Pi.one_apply,renew,ENNReal.ofReal_zero,
    mul_zero,mul_one,lintegral_const,measure_univ,add_zero] at h
  refine le_trans ?_ h.le
  exact add_le_add (mul_le_of_le_one_right' (hf _))
    (lintegral_mono fun u => mul_le_mul_right (hh _ _) _)

theorem rejected_lt (hg : 0 ≤ γ) (ht : 0 ≤ T) (hr : 0 ≤ ρ) (z : Phase E) :
    ∃ q : ℝ≥0∞, q < 1 ∧ ∀ t ∈ Icc 0 T, a.rejected γ (T-t) (fly t z) ≤ q := by
  have hc : Continuous (fun u => b.rate (fly u z)) :=
    b.rate_cont.comp (show Continuous (fun u => fly u z) by unfold fly; fun_prop)
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc.continuousOn
  let M := b.rate (fly s z) + ρ*‖z.2‖^2*T
  let C := ENNReal.ofReal (exp (-(γ*T + T*M)))
  refine ⟨1-C,ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (ENNReal.ofReal_pos.mpr (exp_pos _)).ne',?_⟩
  intro t h
  have hu := sub_nonneg.mpr h.2
  have hi : (∫ u in (0:ℝ)..(T-t), a.upper u (fly t z)) ≤ T*M := by
    have hM : 0 ≤ M := add_nonneg (le_max_right _ _) (by positivity)
    calc
      _ ≤ ∫ _u in (0:ℝ)..(T-t), M := by
        apply intervalIntegral.integral_mono_on hu (a.along _ _ _) intervalIntegrable_const
        intro u h'
        have hj := a.slack (fly t z) u h'.1
        rw [fly_add] at hj
        have hL : b.rate (fly (t+u) z) ≤ b.rate (fly s z) :=
          hmax (show t+u ∈ Icc 0 T from ⟨add_nonneg h.1 h'.1,by linarith [h'.2]⟩)
        have hq := mul_le_mul_of_nonneg_left (show u ≤ T by linarith [h'.2,h.1])
          (show 0 ≤ ρ*‖z.2‖^2 by positivity)
        change a.upper u (fly t z) ≤ M
        change a.upper u (fly t z) - _ ≤ ρ*‖z.2‖^2*u at hj
        unfold M
        linarith
      _ ≤ _ := by
        rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (sub_le_self T h.1) hM
  have hA : C ≤ a.atom γ 1 (T-t) (fly t z) := by
    rw [atom,Pi.one_apply,mul_one]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_self T h.1) hg) hi)))
  have he := a.total hg hu (fly t z)
  rw [a.first,Pi.add_apply,Pi.add_apply] at he
  exact ENNReal.le_sub_of_add_le_left (show C ≠ ∞ from ENNReal.ofReal_ne_top)
    ((add_le_add hA le_add_self).trans he.le)

theorem erase (hg : 0 ≤ γ) (hr : 0 ≤ ρ) (ht : 0 ≤ T) (z : Phase E)
    (hf : f ≤ 1) (hh : ∀ t, H t ≤ genuine b γ)
    (hm : Measurable (Function.uncurry H)) :
    (⨆ n, a.untilTrue γ f H n T z) = b.res γ f H T z := by
  apply le_antisymm
  · apply iSup_le
    intro n
    induction n generalizing T z with
    | zero => exact bot_le
    | succ n ih =>
      rw [untilTrue,← a.peel γ z ht f hm]
      apply add_le_add le_rfl
      apply setLIntegral_mono' measurableSet_Ioo
      intro u hu
      exact add_le_add le_rfl (mul_le_mul_right (ih (sub_nonneg.mpr hu.2.le) _) _)
  obtain ⟨q,hq,hb⟩ := a.rejected_lt hg ht hr z
  have approx (n : ℕ) (t : ℝ) (h : t ∈ Icc 0 T) :
      b.res γ f H (T-t) (fly t z) ≤ a.untilTrue γ f H n (T-t) (fly t z) + q^n := by
    induction n generalizing t with
    | zero => simpa [untilTrue] using res_bound hg (sub_nonneg.mpr h.2) hf hh (fly t z)
    | succ n ih =>
      let x := fly t z
      let J := fun u => a.miss γ u x * q^n
      have hmJ : Measurable J := (a.miss_meas γ x).mul measurable_const
      have hcost : (∫⁻ u in Ioo 0 (T-t), J u) ≤ q^(n+1) := by
        unfold J
        rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top
          (ne_top_of_lt (hq.trans ENNReal.one_lt_top))),pow_succ']
        exact mul_le_mul_left (hb t h) _
      rw [untilTrue,← a.peel γ _ (sub_nonneg.mpr h.2) f hm]
      refine le_trans ?_ (add_le_add le_rfl hcost)
      rw [add_assoc,← lintegral_add_right _ hmJ]
      apply add_le_add le_rfl
      apply setLIntegral_mono' measurableSet_Ioo
      intro u hu
      have hi := ih (t+u) ⟨add_nonneg h.1 hu.1.le,by linarith [hu.2]⟩
      rw [← fly_add,← sub_sub] at hi
      dsimp only [J,x]
      rw [add_assoc,← mul_add]
      exact add_le_add le_rfl (mul_le_mul_right hi _)
  have hl := Filter.Tendsto.const_add (⨆ n, a.untilTrue γ f H n T z)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  apply Filter.Eventually.of_forall
  intro n
  have hi := approx n 0 ⟨le_rfl,ht⟩
  rw [sub_zero,show fly 0 z = z by simp [fly]] at hi
  exact hi.trans (add_le_add (le_iSup (fun i => a.untilTrue γ f H i T z) n) le_rfl)

end Gate
end BPS.Blocks
