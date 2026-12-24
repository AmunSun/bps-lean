module

public import BPS.Conditional

/-! The simulated density operators form a contraction semigroup. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}


open Flow Weighted
variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] (c : b.Initial ρ γ)

@[expose] noncomputable def Initial.backward (c : b.Initial ρ γ) (t : ℝ)
    (g : Space b.phaseLaw) : Space b.phaseLaw :=
  push (b.start_map c.positive) (lift (c.read_map t) g)

theorem Initial.backward_pair (t : ℝ) (g f : Space b.phaseLaw) :
    ⟪c.evolve t g,f⟫ = ⟪g,c.backward t f⟫ := by
  change ⟪push (c.read_map t) (lift (b.start_map c.positive) g),f⟫ = _
  rw [Initial.backward,push,push,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem Initial.backward_eq (t : ℝ) {f : Phase E → ℝ≥0∞}
    (hf : Measurable f) (hi : (∫⁻ z, f z ∂b.phaseLaw) ≠ ∞)
    {g : Space b.phaseLaw} (hg : ⇑g =ᵐ[b.phaseLaw] fun z => (f z).toReal) :
    ⇑(c.backward t g) =ᵐ[b.phaseLaw] fun z => (c.expect t f z).toReal := by
  have := c.probability
  let K := lift (c.read_map t) g
  have hK : Integrable (⇑K) (b.PacketLaw c.positive) :=
    (Lp.memLp K).integrable (by norm_num)
  have he : ⇑(c.backward t g) =ᵐ[b.phaseLaw]
      fun z => ∫ m, K (z,m) ∂marks (stdGaussian E) c.positive := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
      ((Lp.memLp _).integrable (by norm_num)) hK.integral_prod_left
    intro A ha _
    rw [Initial.backward,push_integral _ _ ha]
    have hA : (Prod.fst : Tape E → Phase E) ⁻¹' A = A ×ˢ (univ : Set (Coins E)) := by
      ext z; simp
    rw [hA,setIntegral_prod _ (hK.integrableOn)]
    simp only [setIntegral_univ,K]
  have hu : ⇑K =ᵐ[b.PacketLaw c.positive] fun w => (f (c.read t w)).toReal :=
    (Lp.coeFn_compMeasurePreserving g (c.read_map t)).trans ((c.read_map t).quasiMeasurePreserving.ae hg)
  have hn := (c.read_map t).quasiMeasurePreserving.ae (ae_lt_top hf hi)
  filter_upwards [he,Measure.ae_ae_of_ae_prod hu,Measure.ae_ae_of_ae_prod hn] with z hz hu' hn'
  rw [hz,integral_congr_ae hu',integral_eq_lintegral_of_nonneg_ae (f := fun a => (f (c.read t (z,a))).toReal)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    ((hf.comp ((c.read_map t).measurable.comp (measurable_const.prodMk measurable_id))).ennreal_toReal.aestronglyMeasurable)]
  exact congrArg ENNReal.toReal (lintegral_congr_ae
    (hn'.mono fun _ hx => ENNReal.ofReal_toReal hx.ne))

theorem Initial.backward_set {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {A : Set (Phase E)} (ha : MeasurableSet A) (hA : b.phaseLaw A ≠ ∞) :
    let g := indicatorConstLp 2 ha hA (1:ℝ)
    c.backward (s+t) g = c.backward s (c.backward t g) := by
  let g := indicatorConstLp 2 ha hA (1:ℝ)
  let f := A.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator ha
  have hi : (∫⁻ z, f z ∂b.phaseLaw) ≠ ∞ := by
    unfold f
    rw [lintegral_indicator_const ha,one_mul]
    exact hA
  have hg : ⇑g =ᵐ[b.phaseLaw] fun z => (f z).toReal := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := ha) (hμs := hA) (c := (1:ℝ))] with z hz
    simp only [g,hz,f]
    by_cases h : z ∈ A <;> simp [h]
  have hm : Measurable (c.expect t f) :=
    (hf.comp (c.read_map t).measurable).lintegral_prod_right'
  have hi' := (c.expect_mass t hf).trans_ne hi
  apply Lp.ext
  refine (c.backward_eq _ hf hi hg).trans (Filter.EventuallyEq.trans ?_
    (c.backward_eq s hm hi' (c.backward_eq t hf hi hg)).symm)
  exact (c.expect_comp hs ht hf hi).mono fun _ hz => congrArg ENNReal.toReal hz

theorem Initial.semigroup {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (g : Space b.phaseLaw) :
    c.evolve (s+t) g = c.evolve t (c.evolve s g) := by
  have := c.probability
  apply Lp.ext
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num)) ((Lp.memLp _).integrable (by norm_num))
  intro A ha hA
  rw [← L2.inner_indicatorConstLp_one ha hA.ne,← L2.inner_indicatorConstLp_one ha hA.ne,
    real_inner_comm, c.backward_pair, c.backward_set hs ht ha hA.ne,
    ← c.backward_pair,← c.backward_pair,real_inner_comm]

end BPS.Blocks
