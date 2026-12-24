module

public import BPS.GateErase

/-! Finite cylinders of the entire genuine event history, with the terminal phase. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

/-- A measurable test of the remaining time and *post*-event phase,
allowed to distinguish a refresh from a reflection. -/
structure Probe (E : Type*) [MeasurableSpace E] where
  refresh : Set (ℝ × Phase E)
  bounce : Set (ℝ × Phase E)
  left : MeasurableSet refresh
  right : MeasurableSet bounce

noncomputable def select (b : Blocks E D) (γ : ℝ) (p : Probe E) (W : Reward E) : Reward E :=
  fun t z => ENNReal.ofReal γ * (∫⁻ v,
    p.refresh.indicator (Function.uncurry W) (t,z.1,v) ∂stdGaussian E) +
    ENNReal.ofReal (b.rate z) * p.bounce.indicator (Function.uncurry W) (t,b.turn z)

theorem select_meas (b : Blocks E D) (γ : ℝ) (p : Probe E) {W : Reward E}
    (hw : Measurable (Function.uncurry W)) :
    Measurable (Function.uncurry (select b γ p W)) := by
  apply Measurable.add
  · apply Measurable.mul measurable_const
    apply Measurable.lintegral_prod_right
    exact (hw.indicator p.left).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  exact (b.rate_cont.measurable.ennreal_ofReal.comp measurable_snd).mul
    ((hw.indicator p.right).comp (measurable_fst.prodMk (b.turn_meas.comp measurable_snd)))

omit [BorelSpace E] in
theorem select_bound (b : Blocks E D) (γ : ℝ) (p : Probe E) {W : Reward E}
    (hw : W ≤ 1) (t : ℝ) : select b γ p W t ≤ genuine b γ := by
  have he (s : Set (ℝ × Phase E)) (z : Phase E) :
      s.indicator (Function.uncurry W) (t,z) ≤ 1 :=
    (indicator_le_self' (fun _ _ => bot_le) _).trans (hw t z)
  intro z
  unfold select genuine
  apply add_le_add
  · apply mul_le_of_le_one_right'
    exact (lintegral_mono fun v => he p.refresh (z.1,v)).trans_eq (by simp)
  exact mul_le_of_le_one_right' (he _ _)

abbrev FirstEvent (E : Type*) :=
  (Phase E → ℝ≥0∞) → Reward E → Reward E

/-- One probe per genuine event, then censoring, hence *exactly* the
specified number of genuine events. Clamp unused negative horizons to 0. -/
noncomputable def cylinder (b : Blocks E D) (γ : ℝ) (R : FirstEvent E)
    (f : Phase E → ℝ≥0∞) : List (Probe E) → Reward E
  | [] => fun t => R f 0 (max t 0)
  | p :: ps => fun t => R 0 (select b γ p (cylinder b γ R f ps)) (max t 0)

noncomputable def erased (γ : ℝ) : FirstEvent E :=
  fun f H T z => ⨆ n, a.untilTrue γ f H n T z

set_option maxHeartbeats 500000 in
theorem cylinder_law (hg : 0 ≤ γ) (hr : 0 ≤ ρ) {f : Phase E → ℝ≥0∞}
    (hf : Measurable f) (hf1 : f ≤ 1) (ps : List (Probe E)) :
    cylinder b γ (a.erased γ) f ps = cylinder b γ (b.res γ) f ps ∧
    Measurable (Function.uncurry (cylinder b γ (b.res γ) f ps)) ∧
    cylinder b γ (b.res γ) f ps ≤ 1 := by
  have hR {g : Phase E → ℝ≥0∞} {H : Reward E} (hm : Measurable g) (hl : g ≤ 1)
      (hh : Measurable (Function.uncurry H)) (hu : ∀ t, H t ≤ genuine b γ) :
      (fun t => a.erased γ g H (max t 0)) = (fun t => b.res γ g H (max t 0)) ∧
      Measurable (Function.uncurry (fun t => b.res γ g H (max t 0))) ∧
      (fun t => b.res γ g H (max t 0)) ≤ 1 := by
    refine ⟨funext fun t => funext fun z => a.erase hg hr (le_max_right _ _) z hl hu hh,
      (b.res_meas γ hm hh).comp
        (show Measurable (fun p : ℝ × Phase E => (max p.1 0,p.2)) by fun_prop),
      fun t z => res_bound hg (le_max_right _ _) hl hu z⟩
  induction ps with
  | nil =>
    rw [cylinder,cylinder]
    exact hR hf hf1 (H := 0) measurable_const (fun _ _ => bot_le)
  | cons p ps ih =>
    rw [cylinder,cylinder,ih.1]
    exact hR (g := 0) measurable_zero (fun _ => bot_le)
      (select_meas b γ p ih.2.1) (select_bound b γ p ih.2.2)

end Gate
end BPS.Blocks
