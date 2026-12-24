module

public import BPS.TransportResidual
public import BPS.PhaseCross

/-! Pass the mixed transport pairing through the Poisson approximation. -/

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
variable [IsProbabilityMeasure (law volume b.U)] {a : ℝ}

/- Only the component paired with the even residual enters the mixed form. -/
omit [CompleteSpace D] [IsProbabilityMeasure (law volume b.U)] in
theorem bounded_pair {x : b.VelL} {s K : ℝ} (hk : 0 ≤ K) (h : |s| ≤ ‖x‖ * K) :
    ∃ v : b.VelL, ‖v‖ ≤ K ∧ ⟪x,v⟫ = s := by
  by_cases hx : x = 0
  · rw [hx,norm_zero,zero_mul,abs_nonpos_iff] at h
    exact ⟨0,by simpa using hk,by rw [h,inner_zero_right]⟩
  have hn := norm_pos_iff.mpr hx
  refine ⟨(s/‖x‖^2) • x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_div,abs_sq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h hn.le]
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (by positivity)]

@[expose] noncomputable def remainderPair (a γ : ℝ) (g G S : b.VelL) (l : b.PosL) :=
  ⟪G,b.poisson a l⟫ + ⟪push b.position_map g,l⟫ +
    (γ/√a) * ⟪g,b.poisson a l⟫ - ⟪S,b.poisson a l⟫

theorem remainderPair_est (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (hd : 1 ≤ (Fintype.card ι : ℝ)) {g G S : b.VelL} {φ : Phase E → ℝ}
    (hw : b.PhaseWeak γ g (√a • G)) (hk : HasCompactSupport φ)
    (he : ⇑g =ᵐ[b.phaseLaw] φ) (hs : ⇑S =ᵐ[b.phaseLaw] b.bouncePart a φ)
    (hf : SecondOrder.Test f) {l : b.PosL} (hl : ⇑l =ᵐ[law volume b.U] b.positionL e f) :
    |b.remainderPair a γ g G S l| ≤ ‖b.centeredEven g‖ * (Parity.transport (Fintype.card ι) * ‖l‖) := by
  obtain ⟨R,hr,hb⟩ := b.transportR_bound e hf hd hz hl
  have hj := b.compact_veloc_mem hf hz
  have h := b.core_cross ha hf hw hk he hs hj.coeFn_toLp
  rw [b.transport_pair e hf he hr hl] at h
  have h₁ : b.remainderPair a γ g G S l = ⟪b.centeredEven g,R⟫ := by
    rw [remainderPair,b.poisson_compact e ha hpi hz hf hl hj.coeFn_toLp,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,h,
      ← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr ha).ne']
    ring
  rw [h₁]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem transport_limit (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (hd : 1 ≤ (Fintype.card ι : ℝ)) {g G S : b.VelL} {φ : Phase E → ℝ}
    (hw : b.PhaseWeak γ g (√a • G)) (hk : HasCompactSupport φ)
    (he : ⇑g =ᵐ[b.phaseLaw] φ) (hs : ⇑S =ᵐ[b.phaseLaw] b.bouncePart a φ)
    (u : ℕ → E → ℝ) (hu : ∀ n, SecondOrder.Test (u n))
    (hL : ∀ n, MemLp (b.positionL e (u n)) 2 (law volume b.U))
    (ht : Tendsto (fun n => (hL n).toLp _) atTop (𝓝 (push b.position_map g))) :
    let p := push b.position_map g
    ∃ R : b.VelL, ‖R‖ ≤ Parity.transport (Fintype.card ι) * ‖p‖ ∧
      ⟪G,b.poisson a p⟫ = ⟪b.centeredEven g,R⟫ - ‖p‖^2 -
        (γ/√a)*⟪g,b.poisson a p⟫ + ⟪S,b.poisson a p⟫ := by
  let p := push b.position_map g
  have hc : Continuous (b.remainderPair a γ g G S) := by unfold remainderPair; fun_prop
  have hb := le_of_tendsto_of_tendsto (((hc.tendsto p).comp ht).abs)
    ((ht.norm.const_mul (Parity.transport (Fintype.card ι))).const_mul ‖b.centeredEven g‖)
    (Eventually.of_forall fun n => b.remainderPair_est e ha hpi hz hd hw hk he hs
      (hu n) (hL n).coeFn_toLp)
  obtain ⟨R,hR,hr⟩ := b.bounded_pair (by unfold Parity.transport; positivity) hb
  refine ⟨R,hR,?_⟩
  rw [hr,remainderPair,real_inner_self_eq_norm_sq]
  ring

end BPS.Blocks
