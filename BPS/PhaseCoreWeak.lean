module

public import BPS.PhaseCoreMultiplier

/-! Compact truncation in the graph norm of the distributional adjoint. -/

public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

open Flow Weighted

@[expose] def PhaseTest (γ : ℝ) (g h : b.VelL) : Prop :=
  ∃ φ : Phase E → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
    ⇑g =ᵐ[b.phaseLaw] φ ∧ ⇑h =ᵐ[b.phaseLaw] b.generator γ φ

@[expose] def PhaseWeak (γ : ℝ) (x v : b.VelL) : Prop :=
  ∀ g h, b.PhaseTest γ g h → ⟪v,g⟫ = ⟪x,h⟫

variable [IsProbabilityMeasure (law volume b.U)]

omit [CompleteSpace D] in
theorem phasePi_ae {φ : Phase E → ℝ} {g : b.VelL} (he : ⇑g =ᵐ[b.phaseLaw] φ) :
    ⇑(b.phasePi g) =ᵐ[b.phaseLaw] fun z => ∫ w, φ (z.1,w) ∂stdGaussian E := by
  have hi : Integrable φ b.phaseLaw := ((Lp.memLp g).integrable (by norm_num)).congr he
  have hu : ⇑(push b.position_map g) =ᵐ[law volume b.U]
      fun x => ∫ w, φ (x,w) ∂stdGaussian E := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
      ((Lp.memLp _).integrable (by norm_num)) hi.integral_prod_left
    intro A hA _
    rw [push_integral _ _ hA,integral_congr_ae (ae_restrict_of_ae he)]
    have hS : (Prod.fst : Phase E → E) ⁻¹' A = A ×ˢ (univ : Set E) := by ext; simp
    rw [hS,setIntegral_prod _ (hi.integrableOn)]
    simp only [setIntegral_univ]
  exact (Lp.coeFn_compMeasurePreserving (push b.position_map g) b.position_map).trans
    (b.position_map.quasiMeasurePreserving.ae hu)


omit [BorelSpace E] [IsProbabilityMeasure (law volume b.U)] in
theorem generator_cut {φ : Phase E → ℝ} (hf : ContDiff ℝ 1 φ) (γ : ℝ) (n : ℕ) (z : Phase E) :
    b.generator γ (phaseCut n * φ) z = phaseCut n z * b.generator γ φ z +
      flightD (phaseCut n) z * φ z +
      γ * ((∫ w, phaseCut n (z.1,w) * φ (z.1,w) ∂stdGaussian E) -
        phaseCut n z * ∫ w, φ (z.1,w) ∂stdGaussian E) := by
  have hu := ((phaseCut_smooth n).differentiable (by simp) z).hasFDerivAt
  have hv := (hf.differentiable one_ne_zero z).hasFDerivAt
  unfold generator reflectionTerm flightD
  rw [(hu.mul hv).fderiv]
  simp only [Pi.mul_apply,b.phaseCut_turn,add_apply,smul_apply,smul_eq_mul]
  ring

theorem phaseTest_cut {g h : b.VelL} {γ : ℝ} (hn : b.PhaseTest γ g h) (n : ℕ) :
    b.PhaseTest γ (phaseMul (phaseCut n) g)
      (phaseMul (phaseCut n) h + phaseMul (flightD (phaseCut n)) g +
        γ • (b.phasePi (phaseMul (phaseCut n) g) - phaseMul (phaseCut n) (b.phasePi g))) := by
  obtain ⟨φ,hf,hk,he,hh⟩ := hn
  obtain ⟨C,hC⟩ := phaseCut_uniform (E := E)
  let A := phaseMul (phaseCut n) g
  let B := phaseMul (phaseCut n) h
  let D' := phaseMul (flightD (phaseCut n)) g
  let R := phaseMul (phaseCut n) (b.phasePi g)
  have hA : ⇑A =ᵐ[b.phaseLaw] phaseCut n * φ :=
    (phaseMul_eq (phaseCut_meas n) (phaseCut_le n) g).trans (he.mono fun z hz => by simp [hz])
  refine ⟨phaseCut n * φ,((phaseCut_smooth n).of_le (by simp)).mul hf,hk.mul_left,hA,?_⟩
  have hB : ⇑B =ᵐ[b.phaseLaw] fun z => phaseCut n z * h z :=
    phaseMul_eq (phaseCut_meas n) (phaseCut_le n) h
  have hD : ⇑D' =ᵐ[b.phaseLaw] fun z => flightD (phaseCut n) z * g z :=
    phaseMul_eq (phaseCut_flight_meas n) (hC n) g
  have hR : ⇑R =ᵐ[b.phaseLaw] fun z => phaseCut n z * b.phasePi g z :=
    phaseMul_eq (phaseCut_meas n) (phaseCut_le n) _
  filter_upwards [Lp.coeFn_add (B+D') (γ • (b.phasePi A-R)),Lp.coeFn_add B D',
    Lp.coeFn_smul γ (b.phasePi A-R),Lp.coeFn_sub (b.phasePi A) R,b.phasePi_ae hA,
    b.phasePi_ae he,hB,hD,hR,he,hh] with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  change (B + D' + γ • (b.phasePi A-R)) z = _
  rw [h1,Pi.add_apply,h2,Pi.add_apply,h3,Pi.smul_apply,h4,Pi.sub_apply,
    h5,h7,h8,h9,h6,h10,h11,smul_eq_mul,b.generator_cut hf]
  rfl

theorem phaseWeak_cut {x v : b.VelL} {γ : ℝ} (hw : b.PhaseWeak γ x v) (n : ℕ) :
    b.PhaseWeak γ (phaseMul (phaseCut n) x) (b.phaseCorrection γ x v n) := by
  intro g h hgh
  obtain ⟨C,hC⟩ := phaseCut_uniform (E := E)
  have hu := hw _ _ (b.phaseTest_cut hgh n)
  have hm := phaseMul_pair (phaseCut_meas (E := E) n) (phaseCut_le n) (μ := b.phaseLaw)
  have hd := phaseMul_pair (phaseCut_flight_meas n) (hC n) (μ := b.phaseLaw)
  rw [inner_add_right,inner_add_right,real_inner_smul_right,inner_sub_right,
    ← b.phasePi_pair,← hm x (b.phasePi g)] at hu
  rw [phaseCorrection,inner_add_left,inner_sub_left,real_inner_smul_left,inner_sub_left,
    hm v g,hd x g,hm x h,b.phasePi_pair,hm (b.phasePi x) g,hu]
  ring

variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] {γ : ℝ} (c : b.Initial ρ γ)

omit [IsProbabilityMeasure (law volume b.U)] in
theorem Initial.weak_phase {a δ t : ℝ} (ha : 0 < a) (hδ : 0 < δ) (ht : 0 < t) :
    b.PhaseWeak γ (c.averaged a δ t) (Real.sqrt a • c.velocity a δ t) := by
  rintro g h ⟨φ,hf,hk,hg,hh⟩
  rw [real_inner_smul_left,L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ ((c.weak_generator ha hδ ht hf hk).trans ?_)
  · congr 1
    apply integral_congr_ae
    filter_upwards [hg] with z hz
    rw [hz,Real.inner_apply,mul_comm]
  apply integral_congr_ae
  filter_upwards [hh] with z hz
  rw [hz,Real.inner_apply,mul_comm]


omit [IsProbabilityMeasure (law volume b.U)] in
/-- The averaged density can be approximated in the weak graph by
compactly supported densities. The physical generator is scaled by √a. -/
theorem Initial.phase_compact_graph {a δ t : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ht : 0 < t) :
    ∃ g G : ℕ → b.VelL,
      (∀ n, b.PhaseWeak γ (g n) (Real.sqrt a • G n)) ∧
      (∀ n, ∃ φ : Phase E → ℝ, HasCompactSupport φ ∧ ⇑(g n) =ᵐ[b.phaseLaw] φ) ∧
      Tendsto g atTop (𝓝 (c.averaged a δ t)) ∧
      Tendsto G atTop (𝓝 (c.velocity a δ t)) := by
  have := c.probability
  let x := c.averaged a δ t
  let v := Real.sqrt a • c.velocity a δ t
  have hs := (Real.sqrt_pos.mpr ha).ne'
  refine ⟨fun n => phaseMul (phaseCut n) x,fun n =>
    (Real.sqrt a)⁻¹ • b.phaseCorrection γ x v n,?_,?_,b.phaseCut_L2 x,?_⟩
  · intro n
    rw [smul_inv_smul₀ hs]
    exact b.phaseWeak_cut (c.weak_phase ha hδ ht) n
  · exact fun n => ⟨phaseCut n * ⇑x, (phaseCut_compact n).mul_right,
      phaseMul_eq (phaseCut_meas n) (phaseCut_le n) x⟩
  simpa only [v,inv_smul_smul₀ hs] using
    (b.phaseCorrection_limit γ x v).const_smul (Real.sqrt a)⁻¹

end BPS.Blocks
