module

public import BPS.Renewal

/-! One packet of Algorithm 1 acting on nonnegative measurable rewards. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

@[expose] def valueAt (W : Reward E) (p : Record E) := W p.2.1 p.1

variable {W : Reward E}

theorem branch_law (hg : 0 < γ) (hw : Measurable (Function.uncurry W))
    (z : Phase E) (ht : 0 ≤ T) (n : ℕ) :
    (∫⁻ r, valueAt W (b.stepState (z,T,n) r) ∂draws (stdGaussian E) γ) =
      b.waitW γ T z * W 0 (fly T z) +
      ∫⁻ u in Ioo 0 T, b.waitW γ u z * b.renew γ W (T-u) (fly u z) +
        b.miss γ u z * W (T-u) (fly u z) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hg
  have := draws_prob (stdGaussian E) hg
  by_cases hz : T = 0
  · subst T
    simp [stepState,valueAt,waitW,fly,Race.origin]
  let G := stdGaussian E
  let s := b.signed z
  let B := b.slopeB z
  let F := fun u => ∫⁻ v, W (T-u) ((fly u z).1,v) ∂G
  let L := fun u => ∫⁻ w, W (T-u) ((fly u z).1,b.mark z.1 z.2 u w) ∂Stream.uniform
  have hf : Measurable F := by
    apply Measurable.lintegral_prod_right
    exact hw.comp (show Measurable (fun r : ℝ × E => (T-r.1, (fly r.1 z).1,r.2)) by
      unfold fly; fun_prop)
  have hmark : Measurable (fun p : ℝ × ℝ => b.mark z.1 z.2 p.1 p.2) :=
    b.meas_mark.comp (measurable_const.prodMk measurable_id)
  have hl : Measurable L := by
    apply Measurable.lintegral_prod_right
    exact hw.comp (show Measurable (fun p : ℝ × ℝ =>
      (T-p.1, (fly p.1 z).1,b.mark z.1 z.2 p.1 p.2)) by unfold fly; fun_prop)
  have hb : 0 < B ∨ (s = 0 ∧ B = 0) := by
    by_cases hv : z.2 = 0
    · simp [s,B,signed,slopeB,hv]
    have := b.beta_pos
    left
    unfold B slopeB
    positivity

  let M := fun p : ℝ × ℝ => (p.1,b.proposalTime z.1 z.2 T p.2)
  have hm : Measurable (b.proposalTime z.1 z.2 T) :=
    Race.proposal_meas.comp (show Measurable (fun r : ℝ => (s,B,T,r)) by fun_prop)
  have : IsProbabilityMeasure ((expMeasure 1).map (Race.proposed s B T)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he : ((expMeasure γ).prod (expMeasure 1)).map M =
      (expMeasure γ).prod ((expMeasure 1).map (Race.proposed s B T)) := by
    simpa [Prod.map_def,M] using!
      (Measure.map_prod_map (expMeasure γ) (expMeasure 1) measurable_id hm).symm
  have hc := Race.contest (Race.refresh hg ht) (Race.candidate s B hb ht) hf hl (W 0 (fly T z))
  have hu : Measurable (Race.choose T (W 0 (fly T z)) F L) := by
    unfold Race.choose
    apply Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
    exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (hf.comp measurable_fst) (hl.comp measurable_snd)
  rw [← he,lintegral_map hu (show Measurable M from measurable_fst.prodMk (hm.comp measurable_snd))] at hc
  have hs : Measurable (fun r => valueAt W (b.stepState (z,T,n) r)) := by
    have hx := b.meas_stepState.comp (measurable_const (a := (z,T,n)) |>.prodMk measurable_id)
    exact hw.comp (hx.snd.fst.prodMk hx.fst)
  refine Eq.trans ?_ (hc.trans ?_)
  · rw [draws,lintegral_prod _ hs.aemeasurable]
    apply lintegral_congr
    intro p
    change (∫⁻ w, valueAt W (b.stepState (z,T,n) (p,w)) ∂Stream.uniform.prod G) = _
    simp only [stepState,hz,↓reduceIte,select,Race.choose,M]
    split_ifs
    · simp [valueAt,fly]
    · have hm' : Measurable (fun v => W (T-p.1) ((fly p.1 z).1,v)) :=
        hw.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      unfold valueAt F fly
      erw [← lintegral_map hm' measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
      rfl
    · let c := b.proposalTime z.1 z.2 T p.2
      have hm' : Measurable (fun w => W (T-c) ((fly c z).1,b.mark z.1 z.2 c w)) :=
        hw.comp (measurable_const.prodMk (measurable_const.prodMk
          (hmark.comp (measurable_const.prodMk measurable_id))))
      unfold valueAt L fly
      erw [← lintegral_map hm' measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
      rfl

  have ha (u) : b.waitW γ u z =
      ENNReal.ofReal (exp (-(γ*u))) * ENNReal.ofReal (exp (-Clock.hazard s B u)) := by
    rw [waitW,Race.alive,neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  rw [Time.restrict,ha]
  congr 1
  · ac_rfl
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u hu'
  have hcoin : ENNReal.ofReal (b.env u z) * L u =
      ENNReal.ofReal (b.rate (fly u z)) * W (T-u) (b.turn (fly u z)) +
      ENNReal.ofReal (b.env u z - b.rate (fly u z)) * W (T-u) (fly u z) := by
    rw [← Race.coin (show 0 ≤ b.rate (fly u z) from le_max_right _ _) (b.env_ge z hu'.1.le)]
    congr 1
    apply lintegral_congr
    intro w
    unfold mark turn env signed slopeB fly
    split <;> rfl
  dsimp only
  rw [ENNReal.ofReal_mul hg.le,ENNReal.ofReal_mul (show 0 ≤ Race.upper s B u from le_max_right _ _)]
  change _ + ENNReal.ofReal (b.env u z) * _ * (L u * _) = _
  rw [(show ∀ a b c d : ℝ≥0∞, a*b*(c*d) = (a*c)*(b*d) by intros; ac_rfl)
    (ENNReal.ofReal (b.env u z)),hcoin,renew,miss,ha]
  unfold F G
  ring

theorem packet_bound (hg : 0 < γ) {f : Phase E → ℝ≥0∞} (hf : Measurable f)
    (i : ℕ) (p : Record E) (ht : 0 ≤ p.2.1) :
    (∫⁻ r, valueAt (b.series γ f i) (b.stepState p r) ∂draws (stdGaussian E) γ) ≤
      valueAt (b.series γ f (i+1)) p := by
  obtain ⟨z,t,n⟩ := p
  change 0 ≤ t at ht
  have hw := b.series_meas γ hf i
  rw [b.branch_law hg hw z ht n]
  change _ ≤ b.res γ f (b.renew γ (b.series γ f i)) t z
  rw [← b.peel γ z ht f (b.renew_meas γ hw)]
  have h0 (y : Phase E) : b.series γ f i 0 y ≤ f y := by
    cases i <;> simp [series,res,source,free,surv,live,integrated,fly]
  exact add_le_add (mul_le_mul_of_nonneg_left (h0 _) bot_le)
    (lintegral_mono fun u => add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (b.series_mono γ f i _ _) bot_le))

end BPS.Blocks
