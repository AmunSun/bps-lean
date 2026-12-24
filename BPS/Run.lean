module

public import BPS.Leg

/-! Stopping the event chain. The one-step law below is a hypothesis; it
specifies the *whole* transition on nonnegative test functions. No moment
or integrability hypothesis is imposed on the number of events. -/

public section
open Real MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
namespace BPS.Blocks

variable {E D S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] (b : Blocks E D)

abbrev Record (E : Type*) := (E × E) × ℝ × ℕ
@[expose] def score (F : Score E) (p : Record E) := F p.1.1 p.1.2 p.2.1 p.2.2

structure Test (G : Measure E) (γ : ℝ) (F : Score E) (J : E → ℝ → ℕ → ℝ) : Prop where
  meas : Measurable (score F)
  pos : ∀ x v h n, 0 ≤ h → 0 ≤ F x v h n
  fresh : ∀ x h n, Integrable (fun v => F x v h n) G ∧
    (∫ v, F x v h n ∂G) = J x h n
  cont : ∀ x v h n, Continuous (b.branches γ F J x v h n)

/-- At each step record position, velocity, remaining time and accumulated
events. The stopped sequence is padded with its last record. -/
structure Stages (Q : Measure S) (ρ G : Measure E) (γ T : ℝ) where
  state : ℕ → S → Record E
  meas : ∀ i, Measurable (state i)
  rem : ∀ i, ∀ᵐ s ∂Q, 0 ≤ (state i s).2.1
  start : Q.map (state 0) = (ρ.prod G).map (fun z => (z,T,0))
  move : ∀ i, ∀ᵐ s ∂Q, if (state i s).2.1 = 0 then state (i+1) s = state i s
    else (state (i+1) s).2.1 = 0 ∨ (state (i+1) s).2.2 = (state i s).2.2 + 1
  law : ∀ (F : Score E) J, b.Test G γ F J → ∀ i,
    (∫⁻ s, ENNReal.ofReal (score F (state (i+1) s)) ∂Q) =
      ∫⁻ s, ENNReal.ofReal (score (b.step γ F J) (state i s)) ∂Q


structure Run (Q : Measure S) (ρ G : Measure E) (γ T : ℝ) extends b.Stages Q ρ G γ T where
  Z : S → E × E
  N : S → ℕ
  mz : Measurable Z
  mn : Measurable N
  finish : ∀ᵐ s ∂Q, ∀ᶠ i in atTop, state i s = (Z s,0,N s)

variable {b} {Q : Measure S} {ρ G : Measure E} {γ T : ℝ}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure G]

omit [BorelSpace E] [IsProbabilityMeasure ρ] in
theorem Stages.fatou (r : b.Stages Q ρ G γ T) {F : Score E} {J : E → ℝ → ℕ → ℝ}
    (ht : 0 ≤ T) (hf : b.Test G γ F J)
    (hs : ∀ x v h n, 0 ≤ h → b.step γ F J x v h n ≤ F x v h n)
    (hj : Integrable (fun x => J x T 0) ρ) :
    (∫⁻ s, liminf (fun i => ENNReal.ofReal (score F (r.state i s))) atTop ∂Q) ≤
      ENNReal.ofReal (∫ x, J x T 0 ∂ρ) := by
  let L := fun i s => ENNReal.ofReal (score F (r.state i s))
  have h0 : (∫⁻ s, L 0 s ∂Q) = ENNReal.ofReal (∫ x, J x T 0 ∂ρ) := by
    have hu : Measurable (fun z : E × E => (z,T,(0:ℕ))) := by fun_prop
    have hjp : 0 ≤ᵐ[ρ] fun x => J x T 0 := by
      refine ae_of_all _ fun x => ?_
      change 0 ≤ J x T 0
      rw [← (hf.fresh x T 0).2]
      exact integral_nonneg fun _ => hf.pos _ _ _ _ ht
    unfold L
    rw [← lintegral_map hf.meas.ennreal_ofReal (r.meas 0),r.start,
      lintegral_map hf.meas.ennreal_ofReal hu,
      lintegral_prod (fun z : E × E => ENNReal.ofReal (score F (z,T,0)))
        (hf.meas.ennreal_ofReal.comp hu).aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hj hjp]
    apply lintegral_congr
    intro x
    change (∫⁻ v, ENNReal.ofReal (F x v T 0) ∂G) = ENNReal.ofReal (J x T 0)
    rw [← (hf.fresh x T 0).2,ofReal_integral_eq_lintegral_ofReal (hf.fresh x T 0).1
      (ae_of_all _ fun _ => hf.pos _ _ _ _ ht)]
  have hi (i : ℕ) : (∫⁻ s, L i s ∂Q) ≤ ∫⁻ s, L 0 s ∂Q := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      refine le_trans ?_ ih
      unfold L
      rw [r.law F J hf i]
      apply lintegral_mono_ae
      filter_upwards [r.rem i] with s h
      exact ENNReal.ofReal_le_ofReal (hs _ _ _ _ h)
  rw [← h0]
  exact (lintegral_liminf_le (μ := Q) (f := L) (u := atTop)
    (fun i => (hf.meas.comp (r.meas i)).ennreal_ofReal)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hi).frequently)

omit [BorelSpace E] [IsProbabilityMeasure ρ] in
theorem Run.stop (r : b.Run Q ρ G γ T) {F : Score E} {J : E → ℝ → ℕ → ℝ}
    (ht : 0 ≤ T) (hf : b.Test G γ F J)
    (hs : ∀ x v h n, 0 ≤ h → b.step γ F J x v h n ≤ F x v h n)
    (hj : Integrable (fun x => J x T 0) ρ) :
    Integrable (fun s => F (r.Z s).1 (r.Z s).2 0 (r.N s)) Q ∧
    (∫ s, F (r.Z s).1 (r.Z s).2 0 (r.N s) ∂Q) ≤ ∫ x, J x T 0 ∂ρ := by
  let L := fun i s => ENNReal.ofReal (score F (r.state i s))
  let M := fun s => F (r.Z s).1 (r.Z s).2 0 (r.N s)
  have hm : Measurable M := hf.meas.comp (r.mz.prodMk (measurable_const.prodMk r.mn))
  have hp : 0 ≤ᵐ[Q] M := ae_of_all _ fun _ => hf.pos _ _ _ _ le_rfl
  have he : (∫⁻ s, ENNReal.ofReal (M s) ∂Q) ≤ ENNReal.ofReal (∫ x, J x T 0 ∂ρ) := by
    refine le_trans ?_ (r.toStages.fatou ht hf hs hj)
    apply lintegral_mono_ae
    filter_upwards [r.finish] with s h
    have hl : Tendsto (fun i => L i s) atTop (𝓝 (ENNReal.ofReal (M s))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [h] with i hi'
      simp only [L,hi',score,M]
    exact hl.liminf_eq.ge
  have hint : Integrable M Q :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hp] at he
  apply (ENNReal.ofReal_le_ofReal_iff _).mp he
  apply integral_nonneg
  intro x
  change 0 ≤ J x T 0
  rw [← (hf.fresh x T 0).2]
  exact integral_nonneg fun _ => hf.pos _ _ _ _ ht

theorem Run.radial (r : b.Run Q ρ G γ T) (ht : 0 ≤ T) (hg : 0 ≤ γ)
    {g : ℝ → ℝ} (hc : Continuous g) (hp : ∀ t, 0 ≤ g t)
    (hi : Integrable (fun v => g ‖v‖) G) :
    Integrable (fun s => g ‖(r.Z s).2‖) Q ∧
    (∫ s, g ‖(r.Z s).2‖ ∂Q) ≤ ∫ v, g ‖v‖ ∂G := by
  let m := ∫ v, g ‖v‖ ∂G
  have hm : 0 ≤ m := integral_nonneg fun _ => hp _
  have hf : b.Test G γ (Blocks.radial g γ m) (fun _ _ _ => m) := by
    constructor
    · unfold score Blocks.radial
      fun_prop
    · intro x v h n hh
      unfold Blocks.radial
      have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) hh)
      linarith only [mul_le_mul_of_nonneg_right he hm,mul_nonneg (exp_pos (-γ*h)).le (hp ‖v‖)]
    · intro x h n
      have hi' := (hi.sub (integrable_const m)).const_mul (exp (-γ*h))
      refine ⟨(integrable_const m).add hi',?_⟩
      unfold Blocks.radial
      erw [integral_add (integrable_const m) hi',integral_const_mul,
        integral_sub hi (integrable_const m),integral_const,probReal_univ,one_smul]
      change m + _ * (m-m) = m
      ring
    · intro x v h n
      change Continuous (fun u => b.branches γ (Blocks.radial g γ m) (fun _ _ _ => m) x v h n u)
      have := b.continuous_G
      simp only [branches,Blocks.radial,Geometry.speed,rate,signed,Race.upper]
      fun_prop
  have h := r.stop ht hf (fun x v h n _ => (b.radial_step g γ m x v h n).le) (integrable_const m)
  simpa [Blocks.radial,integral_const,m] using h

variable [IsProbabilityMeasure Q]

theorem Run.radial_eq (r : b.Run Q ρ G γ T) (ht : 0 ≤ T) (hg : 0 ≤ γ)
    {g : ℝ → ℝ} (hc : Continuous g) (hp : ∀ t, 0 ≤ g t) {c : ℝ} (hu : ∀ t, g t ≤ c) :
    (∫ s, g ‖(r.Z s).2‖ ∂Q) = ∫ v, g ‖v‖ ∂G := by
  have hi : Integrable (fun v => g ‖v‖) G := by
    apply (integrable_const c).mono' (hc.measurable.comp measurable_norm).aestronglyMeasurable
    exact ae_of_all _ fun v => by simpa [abs_of_nonneg (hp _)] using hu ‖v‖
  obtain ⟨hf,he⟩ := r.radial ht hg hc hp hi
  have hh := (r.radial ht hg (continuous_const.sub hc) (fun x => sub_nonneg.mpr (hu x))
    ((integrable_const c).sub hi)).2
  erw [integral_sub (integrable_const c) hf,integral_sub (integrable_const c) hi] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  linarith only [he,hh]

theorem capped_limit {X : Type*} [MeasurableSpace X] {P : Measure X} {f : X → ℝ}
      (hu : Integrable f P) (hn : ∀ x, 0 ≤ f x) :
      Tendsto (fun n : ℕ => ∫ x, min (f x) (n:ℝ) ∂P) atTop (𝓝 (∫ x, f x ∂P)) := by
    apply tendsto_integral_of_dominated_convergence f _ hu
    · intro n
      apply ae_of_all
      intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hn x) (Nat.cast_nonneg _))]
      exact min_le_left _ _
    · apply ae_of_all
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (Nat.ceil (f x))] with n hn'
      exact (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn'))).symm
    · exact fun _ => (hu.aemeasurable.min aemeasurable_const).aestronglyMeasurable

theorem Run.speed (r : b.Run Q ρ G γ T) (ht : 0 ≤ T) (hg : 0 ≤ γ)
    (hi : Integrable (fun v => ‖v‖^2) G) :
    (∫ s, ‖(r.Z s).2‖^2 ∂Q) = ∫ v, ‖v‖^2 ∂G := by
  have hf := (r.radial ht hg (g := fun t => t^2) (by fun_prop) sq_nonneg hi).1
  apply tendsto_nhds_unique (capped_limit hf (fun _ => sq_nonneg _))
  apply (capped_limit hi (fun _ => sq_nonneg _)).congr'
  exact Eventually.of_forall fun n => (r.radial_eq ht hg (g := fun t => min (t^2) (n:ℝ))
    (by fun_prop) (fun _ => le_min (sq_nonneg _) (Nat.cast_nonneg _))
    (fun _ => min_le_right _ (n:ℝ))).symm

end BPS.Blocks
