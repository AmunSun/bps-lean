module

public import BPS.PhaseNorm

/-! Extend the weak equation from compact tests to velocity-linear tests. -/

public section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

open Flow Weighted SecondOrder
variable [IsProbabilityMeasure (law volume b.U)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem phaseCut_local {φ : Phase E → ℝ} (hk : HasCompactSupport φ) :
    ∀ᶠ n in atTop, ∀ z ∈ tsupport φ, phaseCut n =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Phase E)
  have ht : Tendsto phaseScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h : Tendsto (fun n => phaseScale n * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const R
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  intro z hz
  have hh : ‖phaseScale n • z‖ < 1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (phaseScale_pos n)]
    have hr := hR hz
    rw [Metric.mem_closedBall,dist_zero_right] at hr
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (phaseScale_pos n).le) hn
  have hc : Continuous (fun y : Phase E => ‖phaseScale n • y‖) := by fun_prop
  filter_upwards [(hc.tendsto z).eventually (gt_mem_nhds hh)] with y hy
  apply phaseProfile.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change ‖(phaseScale n • y).1‖^2 + ‖(phaseScale n • y).2‖^2 ≤ (1:ℝ)
  change ‖phaseScale n • y‖ < (1:ℝ)/2 at hy
  rw [Prod.norm_def,max_lt_iff] at hy
  nlinarith [norm_nonneg (phaseScale n • y).1,norm_nonneg (phaseScale n • y).2]

omit [MeasurableSpace E] [BorelSpace E] in
theorem signedFlight_local {φ : Phase E → ℝ} (hk : HasCompactSupport φ)
    (ψ : Phase E → ℝ) : ∀ᶠ n in atTop, ∀ z,
    φ z * b.signedFlight (phaseCut n * ψ) z = φ z * b.signedFlight ψ z := by
  filter_upwards [phaseCut_local hk] with n hn
  intro z
  by_cases hz : z ∈ tsupport φ
  · have he : phaseCut n * ψ =ᶠ[𝓝 z] ψ := by
      filter_upwards [hn z hz] with y hy
      simp only [Pi.mul_apply,hy,one_mul]
    rw [signedFlight,signedFlight,flightD,flightD,he.fderiv_eq,he.eq_of_nhds,
      Pi.mul_apply,b.phaseCut_turn,(hn z hz).eq_of_nhds,one_mul]
  simp only [image_eq_zero_of_notMem_tsupport hz,zero_mul]

/-- For a compact density, the streaming integral agrees eventually
with its cutoff, while all other pairings are continuous in L². -/
theorem phaseWeak_unbounded {γ a : ℝ} (ha : 0 < a) {g V S w : b.VelL}
    (hw : b.PhaseWeak γ g V) {φ ψ : Phase E → ℝ} (he : ⇑g =ᵐ[b.phaseLaw] φ)
    (hk : HasCompactSupport φ) (hs : ⇑S =ᵐ[b.phaseLaw] b.bouncePart a φ)
    (hf : ContDiff ℝ 1 ψ) (hj : ⇑w =ᵐ[b.phaseLaw] ψ) :
    ⟪V,w⟫ = (∫ z, φ z * b.signedFlight ψ z ∂b.phaseLaw) + √a * ⟪S,w⟫ +
      γ * ⟪b.phasePi g - g,w⟫ := by
  let I := ∫ z, φ z * b.signedFlight ψ z ∂b.phaseLaw
  let f := fun x : b.VelL => I + √a * ⟪S,x⟫ + γ * ⟪b.phasePi g - g,x⟫
  have h : Continuous f := by unfold f; fun_prop
  have hlim : Tendsto (fun n => ⟪V,phaseMul (phaseCut n) w⟫) atTop (𝓝 ⟪V,w⟫) :=
    tendsto_const_nhds.inner (b.phaseCut_L2 w)
  refine tendsto_nhds_unique_of_eventuallyEq hlim ((h.tendsto w).comp (b.phaseCut_L2 w)) ?_
  filter_upwards [b.signedFlight_local hk ψ] with n hn
  have he' : ⇑(phaseMul (phaseCut n) w) =ᵐ[b.phaseLaw] phaseCut n * ψ := by
    filter_upwards [phaseMul_eq (phaseCut_meas n) (phaseCut_le n) w,hj] with z hz hj'
    rw [hz,hj',Pi.mul_apply]
  have hf' : ContDiff ℝ 1 (phaseCut n * ψ) := ((phaseCut_smooth n).of_le (by simp)).mul hf
  rw [b.phaseWeak_split ha hw he hs hf' (phaseCut_compact n).mul_right he',
    integral_congr_ae (ae_of_all _ hn)]
  rfl

omit [CompleteSpace D] [IsProbabilityMeasure (law volume b.U)] in
theorem veloc_flip {u : E → ℝ} {j : b.VelL} (hj : ⇑j =ᵐ[b.phaseLaw] veloc u) :
    lift b.velocity_map j = -j := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving j b.velocity_map,
    b.velocity_map.quasiMeasurePreserving.ae hj,Lp.coeFn_neg j,hj] with z hz hu he hv
  change Lp.compMeasurePreserving _ _ j z = _
  rw [hz,Function.comp_apply,hu,he,Pi.neg_apply,hv]
  simp [veloc,part,flipV]

omit [CompleteSpace D] [IsProbabilityMeasure (law volume b.U)] in
theorem odd_pair {j : b.VelL} (hj : lift b.velocity_map j = -j) (x : b.VelL) :
    ⟪j,(2:ℝ)⁻¹ • (x - lift b.velocity_map x)⟫ = ⟪j,x⟫ := by
  have h := (lift b.velocity_map).inner_map_map j x
  rw [hj,inner_neg_left] at h
  rw [real_inner_smul_right,inner_sub_right]
  linarith only [h]

omit [CompleteSpace D] [IsProbabilityMeasure (law volume b.U)] in
theorem phasePi_veloc_zero {u : E → ℝ} {j : b.VelL}
    (hj : ⇑j =ᵐ[b.phaseLaw] veloc u) (g : b.VelL) : ⟪b.phasePi g,j⟫ = 0 := by
  have h := (lift b.velocity_map).inner_map_map (b.phasePi g) j
  rw [b.phasePi_flip,b.veloc_flip hj,inner_neg_right] at h
  linarith only [h]

theorem core_cross {γ a : ℝ} (ha : 0 < a)
    {u : E → ℝ} (hu : SecondOrder.Test u) {g G S j : b.VelL} (hw : b.PhaseWeak γ g (√a • G))
    {φ : Phase E → ℝ} (hk : HasCompactSupport φ) (he : ⇑g =ᵐ[b.phaseLaw] φ)
    (hS : ⇑S =ᵐ[b.phaseLaw] b.bouncePart a φ) (hj : ⇑j =ᵐ[b.phaseLaw] veloc u) :
    √a * ⟪G,j⟫ = (∫ z, φ z * b.signedFlight (veloc u) z ∂b.phaseLaw) -
      γ * ⟪g,j⟫ + √a * ⟪S,j⟫ := by
  have hf : ContDiff ℝ 1 (veloc u) :=
    ((hu.smooth.fderiv_right (m := 1) (by simp)).comp contDiff_fst).clm_apply contDiff_snd
  have h := b.phaseWeak_unbounded ha hw he hk hS hf hj
  rw [real_inner_smul_left,inner_sub_left,b.phasePi_veloc_zero hj] at h
  rw [h]
  ring

end BPS.Blocks
