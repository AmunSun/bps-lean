module

public import BPS.BounceLimit

/-! The symmetric bounce pairing and its normalized square root. -/

public section

open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
open Weighted SecondOrder


/-- Symmetric part of the bounce generator in the dimensionless clock. -/
@[expose] noncomputable def bouncePart (a : ℝ) (g : Phase E → ℝ) (z : Phase E) :=
  |b.signed z| / (2*√a) * (g (b.turn z) - g z)

omit [MeasurableSpace E] [BorelSpace E] in
theorem turned (z : Phase E) :
    b.turn (b.turn z) = z ∧ b.signed (b.turn z) = -b.signed z := by
  simp [turn,signed,Geometry.involution,Geometry.flip]

omit [MeasurableSpace E] [BorelSpace E] in
theorem pair_point (a : ℝ) (g h : Phase E → ℝ) (z : Phase E) :
    b.bouncePart a g z * h z + b.bouncePart a g (b.turn z) * h (b.turn z) =
      -2 * (b.jumpTest a g z * b.jumpTest a h z) := by
  simp only [bouncePart,jumpTest,jumpRoot,(b.turned z).1,(b.turned z).2,abs_neg]
  rw [show (√(√a))⁻¹ * (√|b.signed z| / 2 * (g (b.turn z) - g z)) *
      ((√(√a))⁻¹ * (√|b.signed z| / 2 * (h (b.turn z) - h z))) =
      ((√(√a))⁻¹)^2 * (√|b.signed z|)^2 / 4 *
        ((g (b.turn z)-g z)*(h (b.turn z)-h z)) by ring,
      inv_pow,sq_sqrt (sqrt_nonneg _),sq_sqrt (abs_nonneg _)]
  simp only [div_eq_mul_inv,mul_inv]
  ring

variable [IsProbabilityMeasure (law volume b.U)]

theorem compact_weight_mem {g t : Phase E → ℝ} (hc : Continuous g)
    (hk : HasCompactSupport g) (ht : Continuous t) (hs : ∀ z, t (b.turn z) = t z) :
    MemLp (fun z => t z * (g (b.turn z)-g z)) 2 b.phaseLaw := by
  have hm : Continuous (fun z => t z * g z) := ht.mul hc
  have h : HasCompactSupport (fun z => t z * g z) := by
    apply HasCompactSupport.of_support_subset_isCompact hk.isCompact
    intro z hz
    by_contra h'
    exact hz (by simp [image_eq_zero_of_notMem_tsupport h'])
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuous hm
  have hw : MemLp (fun z => t z * g z) 2 b.phaseLaw :=
    MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)
  have hi := (hw.comp_measurePreserving b.turn_preserving).sub hw
  simpa only [Function.comp_def,Pi.sub_def,hs,mul_sub] using hi

theorem compact_phase_mem {g : Phase E → ℝ} (a : ℝ) (hc : Continuous g)
    (hk : HasCompactSupport g) :
    MemLp (b.bouncePart a g) 2 b.phaseLaw ∧ MemLp (b.jumpTest a g) 2 b.phaseLaw := by
  have h := b.continuous_G
  have hs : Continuous b.signed := by unfold signed; fun_prop
  refine ⟨b.compact_weight_mem (t := fun z => |b.signed z| / (2*√a)) hc hk
    (by fun_prop) (by intro z; simp only [(b.turned z).2,abs_neg]),?_⟩
  have hJ := b.compact_weight_mem (t := fun z => √|b.signed z| / 2) hc hk
    (by fun_prop) (by intro z; simp only [(b.turned z).2,abs_neg])
  exact hJ.const_smul ((√(√a))⁻¹)

theorem bounce_pair {a : ℝ} {g h : Phase E → ℝ}
    (hg : MemLp (b.bouncePart a g) 2 b.phaseLaw) (hh : MemLp h 2 b.phaseLaw) :
    (∫ z, b.bouncePart a g z * h z ∂b.phaseLaw) =
       - ∫ z, b.jumpTest a g z * b.jumpTest a h z ∂b.phaseLaw := by
  let F := fun z => b.bouncePart a g z * h z
  have hi : Integrable F b.phaseLaw := hg.integrable_mul hh
  have he : (∫ z, F (b.turn z) ∂b.phaseLaw) = ∫ z, F z ∂b.phaseLaw := by
    have hm : AEStronglyMeasurable F (b.phaseLaw.map b.turn) := by
      rw [b.turn_preserving.map_eq]
      exact hi.aestronglyMeasurable
    rw [← integral_map b.turn_meas.aemeasurable hm,b.turn_preserving.map_eq]
  have ht : Integrable (fun z => F (b.turn z)) b.phaseLaw :=
    (hg.comp_measurePreserving b.turn_preserving).integrable_mul
      (hh.comp_measurePreserving b.turn_preserving)
  have hp := integral_congr_ae (ae_of_all b.phaseLaw (b.pair_point a g h))
  rw [integral_const_mul] at hp
  change (∫ z, F z + F (b.turn z) ∂b.phaseLaw) = _ at hp
  rw [integral_add hi ht,he] at hp
  change (∫ z, F z ∂b.phaseLaw) = _
  linarith only [hp]

omit [CompleteSpace D] [IsProbabilityMeasure (law volume b.U)] in
theorem phase_inner {u v : b.VelL} {f g : Phase E → ℝ}
    (hf : ⇑u =ᵐ[b.phaseLaw] f) (hg : ⇑v =ᵐ[b.phaseLaw] g) :
    ⟪u,v⟫ = ∫ z, f z * g z ∂b.phaseLaw := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with z h₁ h₂
  rw [h₁,h₂,Real.inner_apply]


theorem bounce_energy {a : ℝ} {g : Phase E → ℝ} {G S B : b.VelL}
    (hG : ⇑G =ᵐ[b.phaseLaw] g) (hS : ⇑S =ᵐ[b.phaseLaw] b.bouncePart a g)
    (hB : ⇑B =ᵐ[b.phaseLaw] b.jumpTest a g) :
    ⟪S,G⟫ = -‖B‖^2 := by
  rw [b.phase_inner hS hG,← real_inner_self_eq_norm_sq,b.phase_inner hB hB]
  exact b.bounce_pair ((Lp.memLp S).ae_eq hS) ((Lp.memLp G).ae_eq hG)

theorem bounce_cross {a : ℝ} {g : Phase E → ℝ} {S B w C : b.VelL}
    (hS : ⇑S =ᵐ[b.phaseLaw] b.bouncePart a g)
    (hB : ⇑B =ᵐ[b.phaseLaw] b.jumpTest a g)
    (hC : ⇑C =ᵐ[b.phaseLaw] b.jumpTest a w) :
    ⟪S,w⟫ = -⟪B,C⟫ := by
  rw [b.phase_inner hS (Filter.EventuallyEq.rfl (f := ⇑w)),b.phase_inner hB hC]
  exact b.bounce_pair ((Lp.memLp S).ae_eq hS) (Lp.memLp w)

open Filter
open scoped Topology

theorem core_bounce {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {a : ℝ} (ha : 0 < a) (hpi : b.Poincare volume a)
    (hd : 1 ≤ (Fintype.card ι : ℝ)) (hz : 0 < ∫ x, b.U x)
    (p : b.PosL) (u : ℕ → E → ℝ) (hu : ∀ n, SecondOrder.Test (u n))
    (hL : ∀ n, MemLp (b.positionL e (u n)) 2 (law volume b.U))
    (hlim : Tendsto (fun n => (hL n).toLp _) atTop (𝓝 p))
    (hJ : ∀ n, MemLp (veloc (u n)) 2 b.phaseLaw)
    (hlimJ : Tendsto (fun n => √a • (hJ n).toLp _) atTop (𝓝 (b.poisson a p)))
    {g : Phase E → ℝ} (hc : Continuous g) (hk : HasCompactSupport g)
    {G : b.VelL} (hG : ⇑G =ᵐ[b.phaseLaw] g) :
    ∃ S B C : b.VelL, ⇑S =ᵐ[b.phaseLaw] b.bouncePart a g ∧
      ⇑B =ᵐ[b.phaseLaw] b.jumpTest a g ∧ ⇑C =ᵐ[b.phaseLaw] b.jumpTest a (b.poisson a p) ∧
      ‖C‖ ≤ Parity.bounce (Fintype.card ι) * ‖p‖ ∧
      ⟪S,G⟫ = -‖B‖^2 ∧ ⟪S,b.poisson a p⟫ = -⟪B,C⟫ := by
  obtain ⟨C,hC,hbound⟩ := b.poisson_bounce e ha hpi hd hz p u hu hL hlim hJ hlimJ
  obtain ⟨hS,hB⟩ := b.compact_phase_mem a hc hk
  exact ⟨hS.toLp _,hB.toLp _,C,hS.coeFn_toLp,hB.coeFn_toLp,hC,hbound,
    b.bounce_energy hG hS.coeFn_toLp hB.coeFn_toLp,b.bounce_cross hS.coeFn_toLp hB.coeFn_toLp hC⟩

end BPS.Blocks
