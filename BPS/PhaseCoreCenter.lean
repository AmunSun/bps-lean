module

public import BPS.PhaseCoreWeak

/-! A fixed smooth correction removes the mean of approximants
without losing convergence of the generator component. -/

public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

open Flow Weighted
variable [IsProbabilityMeasure (law volume b.U)]

@[expose] noncomputable def phaseOne : b.VelL := Lp.const 2 b.phaseLaw (1:ℝ)

omit [CompleteSpace D] in
theorem phaseOne_pair (x : b.VelL) :
    ⟪b.phaseOne,x⟫ = ∫ z, x z ∂b.phaseLaw := by
  rw [L2.inner_def]
  have ho : ⇑b.phaseOne =ᵐ[b.phaseLaw] fun _ => 1 := Lp.coeFn_const _ _ _
  apply integral_congr_ae
  filter_upwards [ho] with z hz
  rw [hz,Real.inner_apply,one_mul]

omit [CompleteSpace D] in
theorem phaseOne_norm : ⟪b.phaseOne,b.phaseOne⟫ = 1 := by
  rw [b.phaseOne_pair]
  exact integral_eq_const (Lp.coeFn_const _ _ _)

variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] {γ : ℝ} (c : b.Initial ρ γ)

theorem Initial.evolve_one (t : ℝ) : c.evolve t b.phaseOne = b.phaseOne := by
  have he : lift (c.read_map t) b.phaseOne = lift (b.start_map c.positive) b.phaseOne := by
    apply Lp.ext
    have ho : ⇑b.phaseOne =ᵐ[b.phaseLaw] fun _ => 1 := Lp.coeFn_const _ _ _
    exact ((Lp.coeFn_compMeasurePreserving _ (c.read_map t)).trans
      ((c.read_map t).quasiMeasurePreserving.ae ho)).trans
      ((Lp.coeFn_compMeasurePreserving _ (b.start_map c.positive)).trans
        ((b.start_map c.positive).quasiMeasurePreserving.ae ho)).symm
  change push (c.read_map t) (lift (b.start_map c.positive) b.phaseOne) = _
  rw [← he,push_lift]

include c
theorem Initial.weak_one : b.PhaseWeak γ b.phaseOne 0 := by
  rintro g h ⟨φ,hf,hk,hg,hh⟩
  obtain ⟨B,C,p⟩ := b.compact_probe γ hf hk
  have hd := (hasDerivWithinAt_const (0:ℝ) (Ici 0) b.phaseOne).inner ℝ
    (c.backward_deriv p hg hh)
  rw [inner_zero_left,add_zero] at hd
  simp only [← c.backward_pair,c.evolve_one] at hd
  have hz := hasDerivWithinAt_const (0:ℝ) (Ici 0) ⟪b.phaseOne,g⟫
  rw [inner_zero_left]
  exact (hz.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hd.derivWithin (uniqueDiffWithinAt_Ici 0))

theorem Initial.phase_corrector :
    ∃ x v : b.VelL, b.PhaseWeak γ x v ∧ ⟪b.phaseOne,x⟫ ≠ 0 ∧
      ∃ φ : Phase E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ⇑x =ᵐ[b.phaseLaw] φ := by
  have ht : Tendsto (fun n => ⟪b.phaseOne,phaseMul (phaseCut n) b.phaseOne⟫) atTop (𝓝 1) := by
    rw [← b.phaseOne_norm]
    exact tendsto_const_nhds.inner (b.phaseCut_L2 _)
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds zero_lt_one)).exists
  have ho : ⇑b.phaseOne =ᵐ[b.phaseLaw] fun _ => 1 := Lp.coeFn_const _ _ _
  refine ⟨_,_,b.phaseWeak_cut c.weak_one n,ne_of_gt hn,phaseCut n,phaseCut_smooth n,phaseCut_compact n,?_⟩
  filter_upwards [phaseMul_eq (phaseCut_meas n) (phaseCut_le n) b.phaseOne,ho] with z hz he
  rw [hz,he,mul_one]

omit c [IsProbabilityMeasure (law volume b.U)] [CompleteSpace D] in
theorem smooth_sub_phase {x w : b.VelL}
    (hx : ∃ φ : Phase E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ⇑x =ᵐ[b.phaseLaw] φ)
    (hw : ∃ φ : Phase E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ⇑w =ᵐ[b.phaseLaw] φ)
    (r : ℝ) :
    ∃ φ : Phase E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ⇑(x-r • w) =ᵐ[b.phaseLaw] φ := by
  obtain ⟨f,hf,hf',he⟩ := hx
  obtain ⟨g,hg,hg',hd⟩ := hw
  refine ⟨fun z => f z - r*g z,hf.sub (contDiff_const.mul hg),hf'.sub hg'.mul_left,?_⟩
  filter_upwards [Lp.coeFn_sub x (r • w),Lp.coeFn_smul r w,he,hd] with z hz hs hx hw
  simp only [hz,Pi.sub_apply,hs,Pi.smul_apply,hx,hw,smul_eq_mul]

omit c [IsProbabilityMeasure (law volume b.U)] in
theorem weak_sub_phase {x w v y : b.VelL}
    (hx : b.PhaseWeak γ x v) (hw : b.PhaseWeak γ w y) (r : ℝ) :
    b.PhaseWeak γ (x-r • w) (v-r • y) := by
  intro g h hf
  rw [inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,hx _ _ hf,hw _ _ hf]

/-- Smooth points of the physical-time adjoint graph. -/
@[expose] def smoothGraph (b : Blocks E D) (γ : ℝ) : Set (b.VelL × b.VelL) :=
  {p | b.PhaseWeak γ p.1 p.2 ∧ ∃ φ : Phase E → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ⇑p.1 =ᵐ[b.phaseLaw] φ}

theorem Initial.center_closure {x v : b.VelL} (hx : (∫ z, x z ∂b.phaseLaw) = 0)
    (hh : (x,v) ∈ closure (b.smoothGraph γ)) :
    ∃ g G : ℕ → b.VelL, (∀ n, (g n,G n) ∈ b.smoothGraph γ) ∧
      (∀ n, (∫ z, g n z ∂b.phaseLaw) = 0) ∧
      Tendsto g atTop (𝓝 x) ∧ Tendsto G atTop (𝓝 v) := by
  obtain ⟨w,y,hw,hn,hf⟩ := c.phase_corrector
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp hh
  rw [nhds_prod_eq] at ht
  let r := fun n => ⟪b.phaseOne,(p n).1⟫ / ⟪b.phaseOne,w⟫
  have hr : Tendsto r atTop (𝓝 0) := by
    have he : ⟪b.phaseOne,x⟫ = 0 := (b.phaseOne_pair x).trans hx
    have h : Tendsto (fun n => ⟪b.phaseOne,(p n).1⟫) atTop (𝓝 ⟪b.phaseOne,x⟫) :=
      tendsto_const_nhds.inner ht.fst
    simpa only [he,zero_div] using h.div_const ⟪b.phaseOne,w⟫
  refine ⟨fun n => (p n).1-r n • w,fun n => (p n).2-r n • y,?_,?_,?_,?_⟩
  · exact fun n => ⟨weak_sub_phase (hp n).1 hw _,smooth_sub_phase (hp n).2 hf _⟩
  · intro n
    rw [← b.phaseOne_pair,inner_sub_right,real_inner_smul_right,show r n = _ / _ from rfl,
      div_mul_cancel₀ _ hn,sub_self]
  · simpa using ht.fst.sub (hr.smul_const w)
  simpa using ht.snd.sub (hr.smul_const y)

/-- Local smoothing only has to be proved for compactly supported
densities. The velocity of the pair may have an unbounded refresh tail. -/
@[expose] def compactSmoothing (b : Blocks E D) (γ : ℝ) : Prop :=
  ∀ x v : b.VelL, b.PhaseWeak γ x v →
    (∃ φ : Phase E → ℝ, HasCompactSupport φ ∧ ⇑x =ᵐ[b.phaseLaw] φ) →
    (x,v) ∈ closure (b.smoothGraph γ)

omit [IsProbabilityMeasure (law volume b.U)] in
theorem Initial.smooth_phase_of_compact {a δ t : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ht : 0 < t) (hl : b.compactSmoothing γ) :
    ∃ g G : ℕ → b.VelL, (∀ n, (g n,Real.sqrt a • G n) ∈ b.smoothGraph γ) ∧
      (∀ n, (∫ z, g n z ∂b.phaseLaw) = 0) ∧
      Tendsto g atTop (𝓝 (c.averaged a δ t)) ∧
      Tendsto G atTop (𝓝 (c.velocity a δ t)) := by
  have := c.probability
  obtain ⟨y,w,hw,hy,h₁,h₂⟩ := c.phase_compact_graph ha hδ ht
  have hc : (c.averaged a δ t,Real.sqrt a • c.velocity a δ t) ∈ closure (b.smoothGraph γ) :=
    isClosed_closure.mem_of_tendsto (h₁.prodMk_nhds (h₂.const_smul (Real.sqrt a)))
      (Eventually.of_forall fun n => hl _ _ (hw n) (hy n))
  obtain ⟨g,G,hg,hm,htg,htG⟩ := c.center_closure (c.mean_zero a δ t) hc
  have hs := (Real.sqrt_pos.mpr ha).ne'
  refine ⟨g,fun n => (Real.sqrt a)⁻¹ • G n,?_,hm,htg,?_⟩
  · simpa only [smul_inv_smul₀ hs] using hg
  simpa only [inv_smul_smul₀ hs] using htG.const_smul (Real.sqrt a)⁻¹

end BPS.Blocks
