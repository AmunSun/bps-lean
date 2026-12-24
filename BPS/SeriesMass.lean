module

public import BPS.FlightMass

/-! Conservation with a remainder for each finite true-event expansion. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open BPS.Weighted

/-- Including the zero-gradient case, the bounce is a Gaussian symmetry. -/
@[expose] noncomputable def mirror (g : E) : E ≃ₗᵢ[ℝ] E where
  toFun := Geometry.reflect g
  invFun := Geometry.reflect g
  left_inv := Geometry.involution g
  right_inv := Geometry.involution g
  map_add' := by
    intro x y
    simp only [Geometry.reflect,inner_add_left,mul_add,add_div,add_smul]
    abel
  map_smul' := by
    intro c x
    simp only [Geometry.reflect,real_inner_smul_left,RingHom.id_apply,smul_sub,smul_smul]
    rw [mul_left_comm, mul_div_assoc]
  norm_map' := Geometry.speed g

theorem renew_total (γ : ℝ) {W : Reward E} (t : ℝ) (hw : Measurable (W t)) :
    (∫⁻ z, b.renew γ W t z ∂b.phaseLaw) =
      ∫⁻ z, b.flux γ z * W t z ∂b.phaseLaw := by
  have hh : Measurable (fun x => ∫⁻ v, W t (x,v) ∂stdGaussian E) := hw.lintegral_prod_right'
  have hr := b.rate_cont.measurable.ennreal_ofReal
  have hl : Measurable (b.renew γ W t) :=
    (measurable_const.mul (hh.comp measurable_fst)).add (hr.mul (hw.comp b.turn_meas))
  have hm : Measurable (fun z => b.flux γ z * W t z) := (b.flux_meas γ).mul hw

  rw [lintegral_prod _ hl.aemeasurable,lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  have hx : Measurable (fun v => W t (x,v)) := hw.comp (measurable_const.prodMk measurable_id)
  let A := fun v => ENNReal.ofReal (b.rate (x,v)) * W t (b.turn (x,v))
  have ha : Measurable A := (hr.mul (hw.comp b.turn_meas)).comp
    (measurable_const.prodMk measurable_id)
  let L := mirror (b.G x)
  have he : (∫⁻ v, A v ∂stdGaussian E) =
      ∫⁻ v, ENNReal.ofReal (b.rate (x,-v)) * W t (x,v) ∂stdGaussian E := by
    have hs := lintegral_map (μ := stdGaussian E) ha L.continuous.measurable
    rw [stdGaussian_map] at hs
    refine hs.trans ?_
    apply lintegral_congr
    intro v
    change A (Geometry.reflect (b.G x) v) = _
    simp only [A,rate,signed,Geometry.flip,turn,Geometry.involution,inner_neg_left]
  have hc : Measurable (fun v => ENNReal.ofReal γ * W t (x,v)) :=
    measurable_const.mul hx
  unfold renew flux flipV
  simp only [add_mul]
  rw [lintegral_add_left measurable_const,lintegral_add_left hc,
    lintegral_const_mul _ hx,lintegral_const,measure_univ,mul_one]
  exact congrArg (_ + ·) he

variable [IsProbabilityMeasure (law volume b.U)] {f : Phase E → ℝ≥0∞}

theorem series_total (hg : 0 < γ) (ht : 0 ≤ T) (hf : Measurable f) (n : ℕ) :
    (∫⁻ z, b.series γ f (n+1) T z ∂b.phaseLaw) + b.loss γ T (b.series γ f (n+1)) =
      (∫⁻ z, f z ∂b.phaseLaw) + b.loss γ T (b.series γ f n) := by
  have hm := b.series_meas γ hf n
  refine (b.res_total hg ht hf (b.renew_meas γ hm)).trans ?_
  congr 1
  apply lintegral_congr
  intro t
  exact b.renew_total γ t (W := b.series γ f n)
    (hm.comp (measurable_const.prodMk measurable_id))

/-- Cancellation is legitimate even for unbounded rates: the cumulative
loss at each depth is finite by the preceding identity and induction. -/
theorem series_bound (hg : 0 < γ) (ht : 0 ≤ T) (hf : Measurable f)
    (hi : (∫⁻ z, f z ∂b.phaseLaw) ≠ ∞) (n : ℕ) :
    (∫⁻ z, b.series γ f n T z ∂b.phaseLaw) ≤ (∫⁻ z, f z ∂b.phaseLaw) ∧
      b.loss γ T (b.series γ f n) ≠ ∞ := by
  induction n with
  | zero => simp [series,loss]
  | succ n ih =>
    have he := b.series_total hg ht hf n
    have hle : b.loss γ T (b.series γ f n) ≤ b.loss γ T (b.series γ f (n+1)) :=
      lintegral_mono fun t => lintegral_mono fun z =>
        mul_le_mul_of_nonneg_left (b.series_mono γ f n t z) bot_le

    refine ⟨ENNReal.le_of_add_le_add_right ih.2 ((add_le_add le_rfl hle).trans he.le),?_⟩
    exact (lt_of_le_of_lt (le_add_self.trans he.le)
      (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hi,ih.2⟩))).ne

end BPS.Blocks
