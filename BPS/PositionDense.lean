module

public import BPS.PositionCut

/-! Uniqueness of the annihilator of the compact resolvent range. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open SecondOrder Weighted Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology
variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {k f : E → ℝ}


theorem vanishing_fatou {F : ℕ → E → ℝ} (hf : Integrable f) (hi : ∀ n, Integrable (F n))
    (hn : ∀ n x, 0 ≤ F n x) (hl : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hm : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 0)) :
    f =ᵐ[volume] (fun _ => 0) := by
  have h : (∫⁻ x, ENNReal.ofReal (f x)) = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine le_trans ?_ ((lintegral_liminf_le' (f := fun n x => ENNReal.ofReal (F n x))
      (u := atTop) (μ := volume) (fun n => (hi n).aemeasurable.ennreal_ofReal))
      |>.trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [hl] with x hx
      exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq).ge
    have he (n) : (∫⁻ x, ENNReal.ofReal (F n x)) = ENNReal.ofReal (∫ x, F n x) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hn n))).symm
    simp_rw [he]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hm).liminf_eq.trans_le (by simp)
  filter_upwards [hl,(lintegral_eq_zero_iff' hf.aemeasurable.ennreal_ofReal).mp h] with x hx hz
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (ge_of_tendsto hx (Eventually.of_forall fun i => hn i x))

theorem smear_limit {κ : ℕ → ContDiffBump (0:E)} (hf : LocallyIntegrable f)
    (hr : Tendsto (fun n => (κ n).rOut) atTop (𝓝 0))
    (hs : ∀ n, (κ n).rOut ≤ 2*(κ n).rIn) :
    ∀ᵐ x, Tendsto (fun n => smear f ((κ n).normed volume) x) atTop (𝓝 (f x)) := by
  have hl := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr
    (Eventually.of_forall hs) hf
  have he (n) (x : E) : smear f ((κ n).normed volume) x =
      ((κ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x := by
    rw [smear,convolution_eq_swap,convolution_def]
    apply integral_congr_ae
    exact ae_of_all _ fun y => mul_comm _ _
  simp_rw [he]
  exact hl

theorem resolvent_unique (hf : LocallyIntegrable f) (hi : Integrable (b.squareCost f))
    (ho : ∀ g, SecondOrder.Test g → (∫ y, f y * (g y + b.positionL e g y)) = 0) :
    f =ᵐ[volume] (fun _ => 0) := by
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C,χ,hχ,hc⟩ := position_cuts (E := E)
  choose κ hk using fun n => b.local_kernel (hc n).1 (show 0 < δ n by unfold δ; positivity)
  have hr : Tendsto (fun n => (κ n).rOut) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (κ n).rOut_pos.le) (fun n => (hk n).1)
  let k := fun n => (κ n).normed volume
  let p := fun n => smear f (k n)
  let F := fun n x => b.probeWeight (p n) (χ n) x * p n x
  have hu (n) : SecondOrder.Test (k n) :=
    ⟨(κ n).contDiff_normed,(κ n).hasCompactSupport_normed⟩
  have hp (n) := smear_smooth hf (hu n)
  have hF (n) : Integrable (F n) := compact_prod (b.probe_c1 (hp n) (hc n).1).continuous
    (b.probe_compact (hc n).1) (hp n).continuous

  have hn (n x) : 0 ≤ F n x := by
    change 0 ≤ χ n x^2 * p n x * exp (b.V x) * p n x
    rw [show χ n x^2 * p n x * exp (b.V x) * p n x =
      χ n x^2 * (p n x)^2 * exp (b.V x) by ring]
    positivity
  have hl : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (b.squareCost f x)) := by
    filter_upwards [smear_limit hf hr (fun n => (hk n).2.1)] with x hx
    have he : Tendsto (fun n => p n x) atTop (𝓝 (f x)) := hx
    have hv := ((((hχ x).pow 2).mul he).mul_const (exp (b.V x))).mul he
    simpa only [F,probeWeight,one_pow,one_mul,show f x * exp (b.V x) * f x = b.squareCost f x by
      unfold squareCost; ring] using hv
  have hzero : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 0) := by
    have hb := (((((ht.const_mul b.β).add ((ht.const_mul C).const_mul 2)).pow 2).mul_const
      (exp 1)).mul_const (∫ y, b.squareCost f y)).const_mul (Fintype.card ι : ℝ)
    simp only [mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n => integral_nonneg (hn n))
      (fun n => b.smear_estimate e hf hi (hu n) (κ n).nonneg_normed (κ n).integral_normed
        (hc n).1 (hc n).2.1 (hc n).2.2 (hk n).2.2 ho)
  filter_upwards [vanishing_fatou hi hF hn hl hzero] with x hx
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_right (exp_pos _).ne')

end BPS.Blocks
