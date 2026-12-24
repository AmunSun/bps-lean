module

public import BPS.Mix

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {G : Measure E} [IsProbabilityMeasure G]
    {γ h : ℝ} {F : Score E} {J : E → ℝ → ℕ → ℝ}

theorem Test.contest (hf : b.Test G γ F J) (hg : 0 < γ) (x v : E) (n : ℕ) (hh : 0 ≤ h) :
    let P := (expMeasure 1).map (b.proposalTime x v h)
    (∫⁻ p, Race.choose h (ENNReal.ofReal (F (x+h • v) v 0 n)) (refreshScore G F x v h n)
      (b.proposedScore F x v h n) p ∂(expMeasure γ).prod P) =
      ENNReal.ofReal (b.step γ F J x v h n) := by
  let s := ⟪v,b.G x⟫
  let B := b.β*‖v‖^2
  have hb : 0 < B ∨ (s = 0 ∧ B = 0) := by
    by_cases hv : v = 0
    · simp [s,B,hv]
    have := b.beta_pos
    left
    unfold B
    positivity
  have hm : Measurable (b.proposalTime x v h) :=
    Race.proposal_meas.comp (show Measurable (fun z : ℝ => (s,B,h,z)) by fun_prop)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hg
  have : IsProbabilityMeasure ((expMeasure 1).map (Race.proposed s B h)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he := Race.contest (Race.refresh hg hh) (Race.candidate s B hb hh)
    (hf.refresh_meas x v h n) (hf.proposed_meas x v h n) (ENNReal.ofReal (F (x+h • v) v 0 n))
  have hi : IntegrableOn (fun u => Race.alive s B γ u * b.branches γ F J x v h n u) (Ioc 0 h) :=
    ((Race.continuous s B γ).mul (hf.cont x v h n)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 h)]
      (fun u => Race.alive s B γ u * b.branches γ F J x v h n u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (exp_pos _).le (hf.split hg x v n hu).1
  apply he.trans
  unfold step
  dsimp only
  erw [intervalIntegral.integral_of_le hh,ENNReal.ofReal_add
    (mul_nonneg (show 0 ≤ Race.alive s B γ h from (exp_pos _).le) (hf.pos (x+h • v) v 0 n le_rfl)) (integral_nonneg_of_ae hn),
    ENNReal.ofReal_mul (show 0 ≤ Race.alive s B γ h from (exp_pos _).le),ofReal_integral_eq_lintegral_ofReal hi hn]
  have ha (u) : ENNReal.ofReal (Race.alive s B γ u) =
      ENNReal.ofReal (exp (-(γ*u))) * ENNReal.ofReal (exp (-Clock.hazard s B u)) := by
    rw [Race.alive,neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  · rw [ha]
    ac_rfl
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only
  rw [ENNReal.ofReal_mul hg.le,ENNReal.ofReal_mul (show 0 ≤ Race.upper s B u from le_max_right _ _),
    ENNReal.ofReal_mul (show 0 ≤ Race.alive s B γ u from (exp_pos _).le),ha,← (hf.split hg x v n hu).2,mul_add]
  unfold s B
  congr 1 <;> ac_rfl

theorem Test.law (hf : b.Test G γ F J) (hg : 0 < γ) (p : Record E) (hp : 0 ≤ p.2.1) :
    (∫⁻ z, ENNReal.ofReal (score F (b.stepState p z)) ∂draws G γ) =
      ENNReal.ofReal (score (b.step γ F J) p) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hg
  have : IsProbabilityMeasure (draws G γ) := by unfold draws; infer_instance
  obtain ⟨⟨x,v⟩,h,n⟩ := p
  change 0 ≤ h at hp
  by_cases hz : h = 0
  · subst h
    simp [stepState,score,step,Race.origin]
  let M := fun z : ℝ × ℝ => (z.1,b.proposalTime x v h z.2)
  have hm : Measurable (b.proposalTime x v h) := Race.proposal_meas.comp
    (show Measurable (fun z : ℝ => (⟪v,b.G x⟫,b.β*‖v‖^2,h,z)) by fun_prop)
  have he : ((expMeasure γ).prod (expMeasure 1)).map M =
      (expMeasure γ).prod ((expMeasure 1).map (b.proposalTime x v h)) := by
    simpa [Prod.map_def,M] using
      (Measure.map_prod_map (expMeasure γ) (expMeasure 1) measurable_id hm).symm
  have hc := hf.contest hg x v n hp
  dsimp only at hc
  have hu : Measurable (Race.choose h (ENNReal.ofReal (F (x+h • v) v 0 n))
      (refreshScore G F x v h n) (b.proposedScore F x v h n)) := by
    unfold Race.choose
    apply Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
    exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((hf.refresh_meas x v h n).comp measurable_fst)
      ((hf.proposed_meas x v h n).comp measurable_snd)
  rw [← he,lintegral_map hu (show Measurable M from measurable_fst.prodMk (hm.comp measurable_snd))] at hc
  have hs : Measurable (fun z => ENNReal.ofReal (score F (b.stepState ((x,v),h,n) z))) :=
    hf.meas.ennreal_ofReal.comp (b.meas_stepState.comp (measurable_const.prodMk measurable_id))
  refine Eq.trans ?_ hc
  rw [draws,lintegral_prod _ hs.aemeasurable]
  apply lintegral_congr
  intro z
  simp only [stepState,hz,↓reduceIte]
  exact hf.average x v h n (M z)

end BPS.Blocks
