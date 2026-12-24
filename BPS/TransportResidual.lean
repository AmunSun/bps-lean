module

public import BPS.TransportFlight

/-! A centered Gaussian quadratic controls the transport remainder. -/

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

open Flow
variable [IsProbabilityMeasure (law volume b.U)]

@[expose] noncomputable def transportR (f : E → ℝ) (z : Phase E) :=
  b.signedFlight (veloc f) z + b.positionL e f z.1

omit [IsProbabilityMeasure (law volume b.U)] in
theorem transportR_eq (hf : SecondOrder.Test f) (x : E) :
    ⇑(Velocity.quadratic e (b.transportMatrix e f x)) =ᵐ[stdGaussian E]
      fun v => b.transportR e f (x,v) := by
  have h := Velocity.quadratic_eq e (b.transportMatrix e f x)
  simp only [b.transport_trace,sub_neg_eq_add,← b.transport_expansion e hf] at h
  exact h

omit [IsProbabilityMeasure (law volume b.U)] in
theorem transportR_meas (hf : SecondOrder.Test f) :
    Measurable (b.transportR e f) := by
  have he : b.transportR e f = fun z : Phase E =>
      (∑ i, ∑ j, b.transportMatrix e f z.1 i j * (⟪e i,z.2⟫ * ⟪e j,z.2⟫)) +
        b.positionL e f z.1 := by
    ext z
    rw [transportR,← b.transport_expansion e hf]
  have hh (i j) := ((hf.partial (e j)).partial (e i)).smooth.continuous
  have hG := b.continuous_G
  have h : Continuous (fun x => part (b.G x) f x) :=
    (hf.smooth.continuous_fderiv (by simp)).clm_apply hG
  have hl := b.positionL_continuous e hf
  have hm (i j) : Measurable (fun x => b.transportMatrix e f x i j) := by
    have hn (k) : Measurable (fun x => b.normalCoord e x k) := by
      unfold normalCoord
      fun_prop
    exact (hh i j).measurable.sub (h.measurable.mul ((hn i).mul (hn j)))
  rw [he]
  fun_prop

theorem transportR_bound (hf : SecondOrder.Test f) (hd : 1 ≤ (Fintype.card ι : ℝ))
    (hz : 0 < ∫ x, b.U x) {l : b.PosL} (hl : ⇑l =ᵐ[law volume b.U] b.positionL e f) :
    ∃ R : b.VelL, ⇑R =ᵐ[b.phaseLaw] b.transportR e f ∧
      ‖R‖ ≤ Parity.transport (Fintype.card ι) * ‖l‖ := by
  obtain ⟨hi,hb⟩ := b.compact_transport e hf hd hz
  let Q := fun x => Velocity.quadratic e (b.transportMatrix e f x)
  have hm := b.transportR_meas e hf
  have hv (x) : (∫ v, b.transportR e f (x,v)^2 ∂stdGaussian E) = ‖Q x‖^2 := by
    rw [Flow.square]
    exact integral_congr_ae ((b.transportR_eq e hf x).symm.mono fun _ h => congrArg (· ^ 2) h)
  have h : Integrable (fun z => b.transportR e f z ^ 2) b.phaseLaw := by
    rw [integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => ((Lp.memLp (Q x)).ae_eq (b.transportR_eq e hf x)).integrable_sq,?_⟩
    simp only [Real.norm_eq_abs,abs_sq,hv]
    exact hi
  have hr := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr h
  refine ⟨hr.toLp _,hr.coeFn_toLp,?_⟩
  apply le_of_sq_le_sq _ (by unfold Parity.transport; positivity)
  rw [Flow.square,mul_pow,(b.pos_identity hl).2]
  refine le_trans (Eq.le (integral_congr_ae (hr.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h))) ?_
  rw [integral_prod _ h]
  simp only [hv]
  exact hb

omit [CompleteSpace D] [IsProbabilityMeasure (law volume b.U)] in
theorem quadratic_center (H : ι → ι → ℝ) :
    (∫ v, Velocity.quadratic e H v ∂stdGaussian E) = 0 := by
  let c := Lp.const 2 (stdGaussian E) (1:ℝ)
  have ho : ⇑c =ᵐ[stdGaussian E] fun _ => 1 := Lp.coeFn_const _ _ _
  have he (g : Velocity.L E) : ⟪c,g⟫ = ∫ v, g v ∂stdGaussian E := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ho] with v hv
    rw [hv,Real.inner_apply,one_mul]
  have hv (u : E) : ⟪c,Velocity.center u⟫ = 0 := by
    rw [Velocity.center,inner_sub_right,real_inner_smul_right,he,he,
      integral_congr_ae (Velocity.raw_eq _),velocity_square,integral_congr_ae ho]
    simp
  rw [← he]
  simp only [Velocity.quadratic,Velocity.quad,inner_sum,real_inner_smul_right,inner_sub_right,
    hv,sub_self,mul_zero,Finset.sum_const_zero]

theorem transportR_perp (hf : SecondOrder.Test f)
    {R : b.VelL} (hr : ⇑R =ᵐ[b.phaseLaw] b.transportR e f) :
    b.phasePi R = 0 ∧ lift b.velocity_map R = R := by
  constructor
  · apply Lp.ext
    refine (b.phasePi_ae hr).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    refine ae_of_all _ fun z => ?_
    exact (integral_congr_ae (b.transportR_eq e hf z.1).symm).trans (quadratic_center e _)
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving R b.velocity_map).trans (EventuallyEq.trans ?_ hr.symm)
  filter_upwards [b.velocity_map.quasiMeasurePreserving.ae hr] with z hz
  rw [Function.comp_apply,hz]
  simp only [flipV,transportR,b.transport_expansion e hf,inner_neg_right,
    neg_mul_neg]

@[expose] noncomputable def centeredEven (g : b.VelL) :=
  (2:ℝ)⁻¹ • (g + lift b.velocity_map g) - b.phasePi g

theorem even_residual (hf : SecondOrder.Test f) (g : b.VelL)
    {R : b.VelL} (hr : ⇑R =ᵐ[b.phaseLaw] b.transportR e f) :
    ⟪b.centeredEven g,R⟫ = ⟪g,R⟫ := by
  obtain ⟨h₁,h₂⟩ := b.transportR_perp e hf hr
  have hi := (lift b.velocity_map).inner_map_map g R
  rw [h₂] at hi
  rw [centeredEven,inner_sub_left,b.phasePi_pair,h₁,inner_zero_right,real_inner_smul_left,
    inner_add_left,hi]
  ring

theorem transport_pair (hf : SecondOrder.Test f)
    {R g : b.VelL} {l : b.PosL} {φ : Phase E → ℝ} (hg : ⇑g =ᵐ[b.phaseLaw] φ)
    (hr : ⇑R =ᵐ[b.phaseLaw] b.transportR e f) (hl : ⇑l =ᵐ[law volume b.U] b.positionL e f) :
    (∫ z, φ z * b.signedFlight (veloc f) z ∂b.phaseLaw) =
      ⟪b.centeredEven g,R⟫ - ⟪push b.position_map g,l⟫ := by
  have he : ⇑(R - lift b.position_map l) =ᵐ[b.phaseLaw] b.signedFlight (veloc f) := by
    have hu : ⇑(lift b.position_map l) =ᵐ[b.phaseLaw] fun z => b.positionL e f z.1 :=
      (Lp.coeFn_compMeasurePreserving l b.position_map).trans (b.position_map.quasiMeasurePreserving.ae hl)
    filter_upwards [Lp.coeFn_sub R (lift b.position_map l),hr,hu] with z h h₁ h₂
    rw [h,Pi.sub_apply,h₁,h₂,transportR,add_sub_cancel_right]
  rw [← b.phase_inner hg he,inner_sub_right,b.even_residual e hf g hr,push,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

end BPS.Blocks
