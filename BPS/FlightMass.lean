module

public import BPS.Renewal

/-! Free transport: duality by a translation, then exact mass accounting. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open BPS.Weighted

noncomputable abbrev phaseLaw := (law volume b.U).prod (stdGaussian E)
@[expose] noncomputable def flux (γ : ℝ) (z : Phase E) :=
  ENNReal.ofReal γ + ENNReal.ofReal (b.rate (flipV z))

theorem flux_meas (γ : ℝ) : Measurable (b.flux γ) := by
  have := b.rate_cont
  unfold flux flipV
  fun_prop

theorem free_meas (γ : ℝ) {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (b.free γ f)) :=
  (b.surv_meas γ).mul (hf.comp (show Measurable (Function.uncurry (fly (E := E))) by
    unfold Function.uncurry fly; fun_prop))

omit [MeasurableSpace E] [BorelSpace E] in
theorem reverse_total (hg : 0 < γ) (ht : 0 ≤ T) (z : Phase E) :
    b.surv γ T (flipV z) +
      (∫⁻ u in Ioo 0 T, b.flux γ (fly (-u) z) * b.surv γ u (flipV z)) = 1 := by
  let y := flipV z
  let g := fun u => (γ + b.rate (fly u y)) * b.live γ u y
  have hr := b.rate_cont
  have hc : Continuous (fun u : ℝ => b.rate (fly u y)) := by unfold fly; fun_prop
  have hs : Continuous (fun u => b.live γ u y) :=
    (b.live_cont γ).comp (continuous_id.prodMk continuous_const)
  have hcg : Continuous g := (continuous_const.add hc).mul hs
  have hd (u : ℝ) : HasDerivAt (fun t => b.live γ t y) (-g u) u := by
    simpa only [g,neg_mul] using b.live_deriv γ u y

  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := T) (fun u _ => hd u) (hcg.neg.intervalIntegrable _ _)
  have h0 : b.live γ 0 y = 1 := by simp [live,integrated]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_of_le ht,h0] at he
  have hx : b.live γ T y + (∫ u in Ioc 0 T, g u) = 1 := by linarith only [he]
  have hp (u) : 0 ≤ b.rate (fly u y) := le_max_right _ _
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] g :=
    ae_of_all _ fun u => mul_nonneg (add_nonneg hg.le (hp u)) (exp_pos _).le
  have ho := congrArg ENNReal.ofReal hx
  rw [ENNReal.ofReal_one,ENNReal.ofReal_add (show 0 ≤ b.live γ T y from (exp_pos _).le)
    (integral_nonneg_of_ae hn),ofReal_integral_eq_lintegral_ofReal
    (hcg.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hn,Time.restrict] at ho
  refine Eq.trans ?_ ho
  congr 1
  apply lintegral_congr
  intro u
  unfold g
  rw [ENNReal.ofReal_mul (add_nonneg hg.le (hp u)),ENNReal.ofReal_add hg.le (hp u)]
  simp only [flux,fly,flipV,neg_smul,smul_neg,y,surv]

variable [IsProbabilityMeasure (law volume b.U)]
    {p f : Phase E → ℝ≥0∞}

theorem free_dual (γ T : ℝ) (hp : Measurable p) (hf : Measurable f) :
    (∫⁻ z, p z * b.free γ f T z ∂b.phaseLaw) =
      ∫⁻ z, p (fly (-T) z) * (b.surv γ T (flipV z) * f z) ∂b.phaseLaw := by
  have hl : Measurable (fun z => p z * b.free γ f T z) :=
    hp.mul ((b.free_meas γ hf).comp (measurable_const.prodMk measurable_id))
  have hr : Measurable (fun z => p (fly (-T) z) * (b.surv γ T (flipV z) * f z)) :=
    (hp.comp (show Measurable (fly (-T) (E := E)) by unfold fly; fun_prop)).mul
      (((b.surv_meas γ).comp (show Measurable (fun z : Phase E => (T,flipV z)) by
        unfold flipV; fun_prop)).mul hf)
  rw [lintegral_prod_symm' _ hl,lintegral_prod_symm' _ hr]
  apply lintegral_congr
  intro v
  let w := fun x => ENNReal.ofReal (b.U x / ∫ y, b.U y)
  have hw : Measurable w := (b.measurable.div_const _).ennreal_ofReal
  have he (x : E) : w x * b.surv γ T (x,v) =
      w (x+T • v) * b.surv γ T (x+T • v,-v) := by
    unfold w surv live
    dsimp only
    rw [← ENNReal.ofReal_mul' (exp_pos _).le,← ENNReal.ofReal_mul' (exp_pos _).le,
      div_mul_eq_mul_div,div_mul_eq_mul_div,b.balance]

  have hm : Measurable (fun x : E => (x,v)) := by fun_prop
  unfold law
  erw [lintegral_withDensity_eq_lintegral_mul _ hw (hl.comp hm),
    lintegral_withDensity_eq_lintegral_mul _ hw (hr.comp hm)]
  let F := fun x : E => w x * (p (fly (-T) (x,v)) * (b.surv γ T (flipV (x,v)) * f (x,v)))
  change _ = ∫⁻ x, F x
  rw [← lintegral_add_right_eq_self F (T • v)]
  apply lintegral_congr
  intro x
  change w x * (p (x,v) * (b.surv γ T (x,v) * f (x+T • v,v))) = _
  unfold F
  simp only [fly,neg_smul,add_neg_cancel_right,flipV]
  rw [show ∀ a b c d : ℝ≥0∞, a*(b*(c*d)) = (a*c)*(b*d) by intros; ac_rfl,he]
  ac_rfl

theorem free_total (hg : 0 < γ) (ht : 0 ≤ T) (hf : Measurable f) :
    (∫⁻ z, b.free γ f T z ∂b.phaseLaw) +
      (∫⁻ u in Ioo 0 T, ∫⁻ z, b.flux γ z * b.free γ f u z ∂b.phaseLaw) =
      ∫⁻ z, f z ∂b.phaseLaw := by
  let K := fun u z => b.flux γ (fly (-u) z) * (b.surv γ u (flipV z) * f z)
  have hk : Measurable (Function.uncurry K) :=
    ((b.flux_meas γ).comp (show Measurable (fun p : ℝ × Phase E => fly (-p.1) p.2) by
      unfold fly; fun_prop)).mul (((b.surv_meas γ).comp
      (show Measurable (fun p : ℝ × Phase E => (p.1,flipV p.2)) by unfold flipV; fun_prop)).mul
        (hf.comp measurable_snd))
  have hm : Measurable (fun z => b.surv γ T (flipV z) * f z) :=
    ((b.surv_meas γ).comp (show Measurable (fun z : Phase E => (T,flipV z)) by
      unfold flipV; fun_prop)).mul hf
  have he := b.free_dual γ T (measurable_const (a := (1:ℝ≥0∞))) hf
  simp only [one_mul] at he
  simp_rw [he,b.free_dual γ _ (b.flux_meas γ) hf]
  rw [lintegral_lintegral_swap hk.aemeasurable,← lintegral_add_left hm]
  apply lintegral_congr
  intro z
  have hv : Measurable (fun u => b.flux γ (fly (-u) z) * b.surv γ u (flipV z)) :=
    ((b.flux_meas γ).comp (show Measurable (fun u : ℝ => fly (-u) z) by unfold fly; fun_prop)).mul
      ((b.surv_meas γ).comp (measurable_id.prodMk measurable_const))
  simp only [K,← mul_assoc]
  rw [lintegral_mul_const _ hv,← add_mul,b.reverse_total hg ht,one_mul]

variable {H : Reward E}

theorem weighted_source (γ T : ℝ) (hp : Measurable p) (hh : Measurable (Function.uncurry H)) :
    (∫⁻ z, p z * b.source γ H T z ∂b.phaseLaw) =
      ∫⁻ u in Ioo 0 T, ∫⁻ z, p z * b.free γ (H (T-u)) u z ∂b.phaseLaw := by
  let K := fun z u => b.surv γ u z * H (T-u) (fly u z)
  have hk : Measurable (Function.uncurry K) :=
    ((b.surv_meas γ).comp measurable_swap).mul (hh.comp
      (show Measurable (fun a : Phase E × ℝ => (T-a.2,fly a.2 a.1)) by unfold fly; fun_prop))
  have hm (z) : Measurable (K z) := hk.comp (measurable_const.prodMk measurable_id)
  have hn : Measurable (fun a : Phase E × ℝ => p a.1 * K a.1 a.2) :=
    (hp.comp measurable_fst).mul hk
  change (∫⁻ z, p z * (∫⁻ u in Ioo 0 T, K z u) ∂b.phaseLaw) = _
  simp_rw [← lintegral_const_mul _ (hm _)]
  exact lintegral_lintegral_swap hn.aemeasurable

theorem source_total (hg : 0 < γ) (T : ℝ) (hh : Measurable (Function.uncurry H)) :
    (∫⁻ z, b.source γ H T z ∂b.phaseLaw) +
      (∫⁻ t in Ioo 0 T, ∫⁻ z, b.flux γ z * b.source γ H t z ∂b.phaseLaw) =
      ∫⁻ s in Ioo 0 T, ∫⁻ z, H s z ∂b.phaseLaw := by
  let F := fun u s => ∫⁻ z, b.flux γ z * b.free γ (H s) u z ∂b.phaseLaw
  have hm : Measurable (Function.uncurry F) := by
    apply Measurable.lintegral_prod_right
    exact ((b.flux_meas γ).comp measurable_snd).mul
      (((b.surv_meas γ).comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hh.comp (show Measurable (fun a : (ℝ × ℝ) × Phase E =>
          (a.1.2,fly a.1.1 a.2)) by unfold fly; fun_prop)))
  let G := fun s => ∫⁻ z, b.free γ (H s) (T-s) z ∂b.phaseLaw
  have hn : Measurable G := by
    apply Measurable.lintegral_prod_right
    exact ((b.surv_meas γ).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).mul
      (hh.comp (show Measurable (fun a : ℝ × Phase E =>
        (a.1,fly (T-a.1) a.2)) by unfold fly; fun_prop))
  have he := b.weighted_source γ T (measurable_const (a := (1:ℝ≥0∞))) hh
  have hr := Time.reflect T G
  simp only [G,sub_sub_cancel] at hr
  simp only [one_mul] at he
  simp_rw [he,hr,b.weighted_source γ _ (b.flux_meas γ) hh]
  rw [Time.slice T F hm,← lintegral_add_left hn]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  exact b.free_total hg (sub_nonneg.mpr hs.2.le)
    (hf := show Measurable (H s) from hh.comp (measurable_const.prodMk measurable_id))

@[expose] noncomputable def loss (γ T : ℝ) (W : Reward E) :=
  ∫⁻ t in Ioo 0 T, ∫⁻ z, b.flux γ z * W t z ∂b.phaseLaw

set_option maxHeartbeats 600000 in
theorem res_total (hg : 0 < γ) (ht : 0 ≤ T) (hf : Measurable f)
    (hh : Measurable (Function.uncurry H)) :
    (∫⁻ z, b.res γ f H T z ∂b.phaseLaw) + b.loss γ T (b.res γ f H) =
      (∫⁻ z, f z ∂b.phaseLaw) + ∫⁻ t in Ioo 0 T, ∫⁻ z, H t z ∂b.phaseLaw := by
  have hm : Measurable (fun z => b.free γ f T z) :=
    (b.free_meas γ hf).comp (measurable_const.prodMk measurable_id)
  have hn : Measurable (fun a : ℝ × Phase E => b.flux γ a.2 * b.free γ f a.1 a.2) :=
    ((b.flux_meas γ).comp measurable_snd).mul (b.free_meas γ hf)
  have hp (t) : Measurable (fun z => b.flux γ z * b.free γ f t z) :=
    hn.comp (measurable_const.prodMk measurable_id)
  have hi : Measurable (fun t => ∫⁻ z, b.flux γ z * b.free γ f t z ∂b.phaseLaw) :=
    hn.lintegral_prod_right'
  unfold res loss
  rw [lintegral_add_left hm]
  simp_rw [mul_add (b.flux γ _) (b.free γ f _ _) _,lintegral_add_left (hp _)]
  rw [lintegral_add_left hi]
  rw [add_add_add_comm,b.free_total hg ht hf,b.source_total hg T hh]

end BPS.Blocks
