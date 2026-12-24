module

public import BPS.SignedFlight

/-! Norm dissipation on the adjoint graph, by testing the graph relation
with the density and the stationarity relation with its square. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

open Flow Weighted

omit [CompleteSpace D] in
theorem phasePi_norm_pair (g : b.VelL) :
    ⟪b.phasePi g,g⟫ = ‖push b.position_map g‖^2 := by
  rw [← real_inner_self_eq_norm_sq, push, ContinuousLinearMap.adjoint_inner_right]
  rfl

omit [CompleteSpace D] in
theorem phasePi_flip (g : b.VelL) :
    lift b.velocity_map (b.phasePi g) = b.phasePi g := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ _) =
    Lp.compMeasurePreserving _ _ _
  rw [← Lp.compMeasurePreserving_comp_apply]
  rfl

omit [CompleteSpace D] in
theorem phasePi_identity (g : b.VelL) :
    ‖(2:ℝ)⁻¹ • (g + lift b.velocity_map g) - b.phasePi g‖^2 +
      ‖(2:ℝ)⁻¹ • (g - lift b.velocity_map g)‖^2 =
        ‖g‖^2 - ‖push b.position_map g‖^2 := by
  have hr := (lift b.velocity_map).inner_map_map (b.phasePi g) g
  rw [b.phasePi_flip,b.phasePi_norm_pair] at hr
  have hp : ‖b.phasePi g‖ = ‖push b.position_map g‖ := (lift b.position_map).norm_map _
  rw [norm_sub_sq_real,real_inner_comm (b.phasePi g) _,real_inner_smul_right,inner_add_right,
    hr,b.phasePi_norm_pair,hp,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),
    mul_pow,mul_pow,norm_add_sq_real,norm_sub_sq_real,(lift b.velocity_map).norm_map]
  ring

omit [CompleteSpace D] in
theorem normForm_inner (g v : b.VelL) : fderiv ℝ b.normForm g v = ⟪g,v⟫ := by
  have he : b.normForm = (2:ℝ)⁻¹ • (fun x : b.VelL => ‖x‖^2) := by
    funext x
    unfold normForm
    dsimp only [Pi.smul_apply,smul_eq_mul]
    rw [show lift b.position_map (push b.position_map x) = b.phasePi x by rfl,
      add_assoc,b.phasePi_identity]
    ring
  rw [he, ((hasStrictFDerivAt_norm_sq g).hasFDerivAt.const_smul ((2:ℝ)⁻¹)).fderiv]
  simp [two_smul]
  ring

variable [IsProbabilityMeasure (law volume b.U)]

omit [CompleteSpace D] in
theorem phasePi_one_eq : b.phasePi b.phaseOne = b.phaseOne := by
  have ho : ⇑b.phaseOne =ᵐ[b.phaseLaw] fun _ => 1 := Lp.coeFn_const _ _ _
  apply Lp.ext
  filter_upwards [b.phasePi_ae ho,ho] with z hz hu
  rw [hz,hu]
  simp

omit [BorelSpace E] [IsProbabilityMeasure (law volume b.U)] in
theorem signedFlight_split {a : ℝ} (ha : 0 < a) (γ : ℝ) (ψ : Phase E → ℝ) (z : Phase E) :
    b.generator γ ψ z =
      b.signedFlight ψ z + √a * b.bouncePart a ψ z +
        γ * ((∫ w, ψ (z.1,w) ∂stdGaussian E) - ψ z) := by
  have hs := (sqrt_pos.mpr ha).ne'
  unfold generator signedFlight bouncePart reflectionTerm rate
  rcases le_total 0 (b.signed z) with h|h
  · rw [abs_of_nonneg h,max_eq_left h]
    field_simp
    ring
  rw [abs_of_nonpos h,max_eq_right h]
  field_simp
  ring

theorem signedFlight_mem {ψ : Phase E → ℝ} (hf : ContDiff ℝ 1 ψ)
    (hk : HasCompactSupport ψ) : MemLp (b.signedFlight ψ) 2 b.phaseLaw := by
  obtain ⟨B,C,p⟩ := b.compact_probe 0 hf hk
  have hm : MemLp (b.generator 0 ψ) 2 b.phaseLaw := MemLp.of_bound
    p.gen.aestronglyMeasurable C (ae_of_all _ (fun z => by simpa using p.cost z))
  have h := (b.compact_phase_mem 1 hf.continuous hk).1
  have hs : b.signedFlight ψ = b.generator 0 ψ - b.bouncePart 1 ψ := by
    funext z
    simp [b.signedFlight_split (a := 1) one_pos]
  rw [hs]
  exact hm.sub h

/-- Strip off the symmetric reflection and refreshment operators. No
integration by parts in the position variable is needed. -/
theorem phaseWeak_split {γ a : ℝ} (ha : 0 < a) {g V S w : b.VelL}
    (hw : b.PhaseWeak γ g V) {φ ψ : Phase E → ℝ} (he : ⇑g =ᵐ[b.phaseLaw] φ)
    (hs : ⇑S =ᵐ[b.phaseLaw] b.bouncePart a φ) (hf : ContDiff ℝ 1 ψ)
    (hk : HasCompactSupport ψ) (hj : ⇑w =ᵐ[b.phaseLaw] ψ) :
    ⟪V,w⟫ = (∫ z, φ z * b.signedFlight ψ z ∂b.phaseLaw) + √a * ⟪S,w⟫ +
      γ * ⟪b.phasePi g - g,w⟫ := by
  have hA := b.signedFlight_mem hf hk
  have hS := (b.compact_phase_mem a hf.continuous hk).1
  let A := hA.toLp _
  let R := hS.toLp _
  have hR : ⟪g,R⟫ = ⟪S,w⟫ := by
    rw [real_inner_comm R g,b.phase_inner hS.coeFn_toLp he,b.phase_inner hs hj,
      b.bounce_pair hS ((Lp.memLp _).ae_eq he),
      b.bounce_pair ((Lp.memLp _).ae_eq hs) ((Lp.memLp _).ae_eq hj)]
    simp_rw [mul_comm (b.jumpTest a ψ _)]
  have htest : b.PhaseTest γ w (A + √a • R + γ • (b.phasePi w - w)) := by
    refine ⟨ψ,hf,hk,hj,?_⟩
    filter_upwards [Lp.coeFn_add (A + √a • R) (γ • (b.phasePi w - w)),
      Lp.coeFn_add A (√a • R),Lp.coeFn_smul (√a) R,Lp.coeFn_smul γ (b.phasePi w - w),
      Lp.coeFn_sub (b.phasePi w) w,b.phasePi_ae hj,hA.coeFn_toLp,hS.coeFn_toLp,hj]
      with z h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [h1,Pi.add_apply,h2,h3,h4,Pi.smul_apply,h5,Pi.sub_apply,h6,A,R,h7,h8,h9,
      smul_eq_mul,b.signedFlight_split ha]
  rw [hw _ _ htest,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,inner_sub_right,inner_sub_left,b.phasePi_pair,hR,
    b.phase_inner he hA.coeFn_toLp]

omit [MeasurableSpace E] [BorelSpace E] in
theorem stream_product {φ : Phase E → ℝ} (hf : ContDiff ℝ 1 φ) (z : Phase E) :
    b.signedFlight (φ * φ) z - 2 * (φ z * b.signedFlight φ z) =
      b.signed z / 2 * (φ (b.turn z) - φ z)^2 := by
  have h := (hf.differentiable one_ne_zero z).hasFDerivAt
  unfold signedFlight flightD
  rw [(h.mul h).fderiv]
  simp only [Pi.mul_apply,add_apply,smul_apply,smul_eq_mul]
  ring

/-- The product-rule defect of the signed bounce is odd under reflection. -/
theorem stream_square {φ : Phase E → ℝ} (hf : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (hm : MemLp φ 2 b.phaseLaw) :
    (∫ z, b.signedFlight (φ * φ) z ∂b.phaseLaw) =
      2 * ∫ z, φ z * b.signedFlight φ z ∂b.phaseLaw := by
  let F := fun z => b.signedFlight (φ * φ) z - 2 * (φ z * b.signedFlight φ z)
  have h1 := (b.signedFlight_mem (hf.mul hf) hk.mul_right).integrable (by norm_num)
  have h2 := (hm.integrable_mul (b.signedFlight_mem hf hk)).const_mul 2
  have hi : Integrable F b.phaseLaw := h1.sub h2
  have hanti : (fun z => F (b.turn z)) = fun z => -F z := by
    funext z
    simp only [F,b.stream_product hf,(b.turned z).1,(b.turned z).2]
    ring
  have he : (∫ z, F (b.turn z) ∂b.phaseLaw) = ∫ z, F z ∂b.phaseLaw := by
    have hm' : AEStronglyMeasurable F (b.phaseLaw.map b.turn) := by
      rw [b.turn_preserving.map_eq]
      exact hi.aestronglyMeasurable
    rw [← integral_map b.turn_meas.aemeasurable hm',b.turn_preserving.map_eq]
  rw [hanti,integral_neg] at he
  have hz : (∫ z, F z ∂b.phaseLaw) = 0 := by linarith only [he]
  unfold F at hz
  erw [integral_sub h1 h2,integral_const_mul] at hz
  exact sub_eq_zero.mp hz

theorem stream_norm {γ a : ℝ} (ha : 0 < a) (ho : b.PhaseWeak γ b.phaseOne 0)
    {φ : Phase E → ℝ} (hf : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (hm : MemLp φ 2 b.phaseLaw) : (∫ z, φ z * b.signedFlight φ z ∂b.phaseLaw) = 0 := by
  have h1 : ⇑b.phaseOne =ᵐ[b.phaseLaw] fun _ => 1 := Lp.coeFn_const _ _ _
  have h0 : ⇑(0 : b.VelL) =ᵐ[b.phaseLaw] b.bouncePart a (fun _ => 1) := by
    exact ae_of_all _ (fun _ => by simp [bouncePart])
  obtain ⟨B,hB⟩ := hk.mul_right (f' := φ) |>.exists_bound_of_continuous
    (hf.continuous.mul hf.continuous)
  have hs : MemLp (φ * φ) 2 b.phaseLaw := MemLp.of_bound
    (hf.continuous.mul hf.continuous).aestronglyMeasurable B (ae_of_all _ hB)
  have h := b.phaseWeak_split ha ho h1 h0 (hf.mul hf) hk.mul_right hs.coeFn_toLp
  simp only [b.phasePi_one_eq,sub_self,inner_zero_left,mul_zero,add_zero,one_mul] at h
  change 0 = ∫ z, b.signedFlight (φ * φ) z ∂b.phaseLaw at h
  rw [b.stream_square hf hk hm] at h
  linarith only [h]

/-- First form of the §E.4 estimate. The only graph inputs are the adjoint equation
and stationarity; neither dissipation nor a pointwise adjoint is assumed. -/
theorem core_norm {γ a : ℝ} (ha : 0 < a) (ho : b.PhaseWeak γ b.phaseOne 0)
    {g G B : b.VelL} (hw : b.PhaseWeak γ g (√a • G))
    {φ : Phase E → ℝ} (hf : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (he : ⇑g =ᵐ[b.phaseLaw] φ) (hB : ⇑B =ᵐ[b.phaseLaw] b.jumpTest a φ) :
    fderiv ℝ b.normForm g G = -(γ / √a) *
      (‖(2:ℝ)⁻¹ • (g + lift b.velocity_map g) - b.phasePi g‖^2 +
        ‖(2:ℝ)⁻¹ • (g - lift b.velocity_map g)‖^2) - ‖B‖^2 := by
  have hs := (b.compact_phase_mem a hf.continuous hk).1
  have h := b.phaseWeak_split ha hw he hs.coeFn_toLp hf hk he
  rw [real_inner_smul_left,b.stream_norm ha ho hf hk ((Lp.memLp _).ae_eq he),
    b.bounce_energy he hs.coeFn_toLp hB,inner_sub_left,b.phasePi_norm_pair,
    real_inner_self_eq_norm_sq] at h
  rw [b.normForm_inner,real_inner_comm G g,b.phasePi_identity]
  have hp := (sqrt_pos.mpr ha).ne'
  field_simp
  linarith only [h]

end BPS.Blocks
