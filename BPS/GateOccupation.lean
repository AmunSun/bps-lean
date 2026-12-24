module

public import BPS.GateCharge

/-! Time integrals of the finite-depth endpoint law; exchange of event and observation times on the triangle. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

noncomputable def during (W : Reward E) : Reward E :=
  fun t z => ∫⁻ u in Ioo 0 t, W u z

variable {W : Reward E} {f : Phase E → ℝ≥0∞}

theorem jump_during (γ : ℝ) (hw : Measurable (Function.uncurry W)) :
    a.jump γ (during W) = during (a.jump γ W) := by
  funext t z
  let g := fun u v => a.waitW γ u z * b.renew γ W v (fly u z) +
                      a.miss γ u z * W v (fly u z)
  have hp : Measurable (fun p : ℝ × ℝ => (p.2,fly p.1 z)) := by unfold fly; fun_prop
  have hm : Measurable (Function.uncurry g) :=
    (((a.wait_meas γ z).comp measurable_fst).mul ((b.renew_meas γ hw).comp hp)).add
      (((a.miss_meas γ z).comp measurable_fst).mul (hw.comp hp))
  refine Eq.trans ?_ (Time.triangle t g hm)
  apply lintegral_congr
  intro u
  have hv : Measurable (fun v => b.renew γ W v (fly u z)) :=
    (b.renew_meas γ hw).comp (measurable_id.prodMk measurable_const)
  have hn : a.miss γ u z ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hw' : Measurable (fun p : ℝ × E => W p.1 ((fly u z).1,p.2)) :=
    hw.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  dsimp only [g]
  rw [lintegral_add_left (f := fun v => a.waitW γ u z * b.renew γ W v (fly u z)) (measurable_const.mul hv),lintegral_const_mul' _ _ hn,
    lintegral_const_mul' _ _ (show a.waitW γ u z ≠ ∞ from ENNReal.ofReal_ne_top)]
  simp only [renew,during]
  rw [lintegral_add_left (f := fun v => ENNReal.ofReal γ * ∫⁻ w, W v ((fly u z).1,w) ∂stdGaussian E) (measurable_const.mul hw'.lintegral_prod_right'),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (f := fun v w => W v ((fly u z).1,w)) hw'.aemeasurable]

theorem paid (γ : ℝ) (hf : Measurable f) (n : ℕ) :
    a.charges γ (a.pay γ f) n = during (a.stop γ f n) := by
  induction n with
  | zero => funext t z; simp [charges,during,stop]
  | succ n ih =>
    rw [charges,stop,ih,a.jump_during γ (a.stop_meas γ hf n)]
    funext t z
    have ha : Measurable (fun u => a.atom γ f u z) :=
      (a.atom_meas γ hf).comp (measurable_id.prodMk measurable_const)
    simp only [during,Pi.add_apply,lintegral_add_left ha]
    rfl

theorem reward_bound (γ : ℝ) (hf : Measurable f) {R : Reward E}
    (h : ∀ t, 0 ≤ t → R t ≤ a.pay γ f t) (n : ℕ) (ht : 0 ≤ T) (z : Phase E) :
    a.charges γ R n T z ≤ during (b.kernel γ f) T z := by
  have h₁ (m : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      a.charges γ R m s ≤ a.charges γ (a.pay γ f) m s := by
    induction m generalizing s with
    | zero => exact le_rfl
    | succ m ih =>
      intro x
      rw [charges,charges]
      exact add_le_add (h s hs x) (a.jump_mono γ x ih)
  refine (h₁ n T ht z).trans ?_
  rw [a.paid γ hf n]
  apply setLIntegral_mono' measurableSet_Ioo
  intro u hu
  exact (a.stop_le_series γ hf n hu.1.le z).trans
    (le_iSup (fun k => b.series γ f k u z) n)

theorem partial_events (γ : ℝ) (n : ℕ) :
    a.charges γ (a.jump γ 1) n = ∑ i ∈ Finset.range n, a.tail γ (i+1) := by
  induction n with
  | zero => simp [charges]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    clear ih
    induction n with
    | zero =>
      rw [charges,charges,tail]
      funext t z
      simp [jump,renew,tail,charges]
    | succ n ih =>
      rw [charges]
      conv => lhs; rw [ih]
      rw [add_comm (a.charges _ _ n),
        a.jump_add γ (a.tail_meas γ _)]
      rw [show a.tail γ (n+1+1) = a.jump γ (a.tail γ (n+1)) by rw [tail]]
      change _ = (a.jump γ 1 + a.jump γ (a.charges γ (a.jump γ 1) n)) + _
      ac_rfl

noncomputable def bill (b : Blocks E D) (ρ γ : ℝ) (z : Phase E) :=
  genuine b γ z + budget ρ z

theorem first_cost (hg : 0 ≤ γ) (hr : 0 ≤ ρ) :
    ∀ t, 0 ≤ t → a.jump γ 1 t ≤ a.pay γ (bill b ρ γ) t := by
  intro t ht z
  rw [a.first,Pi.add_apply,Pi.add_apply]
  refine (add_le_add le_rfl (a.first_reject hg hr ht z)).trans_eq ?_
  have hm : Measurable (fun u => a.waitW γ u z * budget ρ (fly u z)) :=
    (a.wait_meas γ z).mul (show Measurable (fun _ : ℝ => budget ρ z) from measurable_const)
  simp only [pay,bill,mul_add,lintegral_add_right _ hm]

end Gate
end BPS.Blocks
