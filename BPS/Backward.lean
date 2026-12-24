module

public import BPS.Barrier

/-! Strong backward derivatives from the two signed comparisons. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}


open Flow Weighted Filter
open scoped Topology
variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] (c : b.Initial ρ γ)
    {B C : ℝ} {φ D₀ L : Phase E → ℝ} (p : b.Probe γ B C φ D₀ L)

theorem Initial.backward_zero (g : b.VelL) : c.backward 0 g = g := by
  apply ext_inner_left ℝ
  intro x
  rw [← c.backward_pair,c.evolve_zero]

theorem Initial.backward_neg (t : ℝ) (g : b.VelL) : c.backward t (-g) = -c.backward t g := by
  apply ext_inner_left ℝ
  intro x
  rw [inner_neg_right,← c.backward_pair,← c.backward_pair,inner_neg_right]

theorem Initial.backward_shift (t B : ℝ) (g : b.VelL) [IsProbabilityMeasure (law volume b.U)] :
    c.backward t (Lp.const 2 b.phaseLaw B + g) = Lp.const 2 b.phaseLaw B + c.backward t g := by
  have he : lift (c.read_map t) (Lp.const 2 b.phaseLaw B) =
      lift (b.start_map c.positive) (Lp.const 2 b.phaseLaw B) := by
    apply Lp.ext
    have hh : ⇑(Lp.const 2 b.phaseLaw B) =ᵐ[b.phaseLaw] fun _ => B := Lp.coeFn_const _ _ _
    exact ((Lp.coeFn_compMeasurePreserving _ (c.read_map t)).trans
      ((c.read_map t).quasiMeasurePreserving.ae hh)).trans
      ((Lp.coeFn_compMeasurePreserving _ (b.start_map c.positive)).trans
        ((b.start_map c.positive).quasiMeasurePreserving.ae hh)).symm
  rw [Initial.backward,map_add,he,map_add,push_lift]
  rfl

include p
theorem Initial.increment (ht : 0 ≤ T) {g : b.VelL} (he : ⇑g =ᵐ[b.phaseLaw] φ) :
    ∀ᵐ z ∂b.phaseLaw, c.backward T g z - g z ≤ b.defect γ C L z T := by
  have := c.probability
  let k := Lp.const 2 b.phaseLaw B
  let F := upperTest B C φ 0
  have hf : Measurable F := by
    unfold F upperTest
    exact ((measurable_const.add p.cont.measurable).add measurable_const).ennreal_ofReal
  have hn (z) : 0 ≤ B + φ z := by simpa using p.pos z (le_refl (0:ℝ))
  have hi : Integrable (fun z => B + φ z) b.phaseLaw :=
    (integrable_const _).add (((Lp.memLp g).integrable (by norm_num)).congr he)
  have hfin : (∫⁻ z, F z ∂b.phaseLaw) ≠ ∞ := by
    simp only [F,upperTest,mul_zero,add_zero,← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ hn),ENNReal.ofReal_ne_top,ne_eq,not_false_eq_true]
  have hk : ⇑k =ᵐ[b.phaseLaw] fun _ => B := Lp.coeFn_const _ _ _
  have hkg : ⇑(k+g) =ᵐ[b.phaseLaw] fun z => (F z).toReal := by
    filter_upwards [Lp.coeFn_add k g,hk,he] with z h₁ h₂ h₃
    simp only [h₁,Pi.add_apply,h₂,h₃,F,upperTest,mul_zero,add_zero,ENNReal.toReal_ofReal (hn z)]
  have hh := c.backward_eq T hf hfin hkg
  rw [show c.backward T (k+g) = k+c.backward T g from c.backward_shift T B g] at hh
  filter_upwards [hh,Lp.coeFn_add k (c.backward T g),hk,he,c.expect_le ht hf] with z h h₁ h₂ h₃ h₄
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (h₄.trans (p.major_kernel c.positive ht z))
  rw [ENNReal.toReal_ofReal (p.major_step c.positive ht z).1,← h,h₁,Pi.add_apply,h₂,← h₃] at hu
  linarith only [hu]

theorem Initial.slope_bounds (ht : 0 < T) {g : b.VelL} (he : ⇑g =ᵐ[b.phaseLaw] φ) :
    let q := slope (fun t => c.backward t g) 0 T
    ∀ᵐ z ∂b.phaseLaw, |q z| ≤ C ∧
      -(b.defect γ C (-L) z T / T) ≤ q z ∧ q z ≤ b.defect γ C L z T / T := by
  have he' : ⇑(-g) =ᵐ[b.phaseLaw] -φ := (Lp.coeFn_neg g).trans he.neg
  have h := c.increment p.neg ht.le he'
  rw [c.backward_neg] at h
  dsimp only
  rw [slope_def_module,sub_zero,c.backward_zero]
  filter_upwards [h,c.increment p ht.le he,Lp.coeFn_neg g,Lp.coeFn_neg (c.backward T g),
    Lp.coeFn_smul T⁻¹ (c.backward T g - g),Lp.coeFn_sub (c.backward T g) g] with z hlo hhi hn hn' hs hd
  simp only [hn,hn',Pi.neg_apply] at hlo
  simp only [hs,Pi.smul_apply,hd,Pi.sub_apply,smul_eq_mul,← div_eq_inv_mul]
  have h₁ := div_le_div_of_nonneg_right hhi ht.le
  have h₂ : -(b.defect γ C (-L) z T / T) ≤ (c.backward T g z - g z) / T := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith only [hlo]) ht.le
  refine ⟨abs_le.mpr ⟨le_trans (neg_le_neg ?_) h₂,h₁.trans ?_⟩,h₂,h₁⟩
  · exact (div_le_iff₀ ht).mpr (p.neg.defect_le ht.le z)
  exact (div_le_iff₀ ht).mpr (p.defect_le ht.le z)

omit c [BorelSpace E] in
theorem Probe.defect_tendsto (z : Phase E) :
    Tendsto (fun t => b.defect γ C L z t / t) (𝓝[>] 0) (𝓝 (L z)) := by
  have h := (p.defect_deriv z).tendsto_slope_zero_right
  simpa only [zero_add,show b.defect γ C L z 0 = 0 by simp [defect],sub_zero,smul_eq_mul,
    div_eq_inv_mul] using h

theorem Initial.slope_seq {g : b.VelL} (he : ⇑g =ᵐ[b.phaseLaw] φ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0)) :
    ∀ᵐ z ∂b.phaseLaw, Tendsto (fun i => slope (fun u => c.backward u g) 0 (t i) z)
      atTop (𝓝 (L z)) := by
  have hp := ht.eventually self_mem_nhdsWithin
  let q := fun i => slope (fun u => c.backward u g) 0 (t i)
  have hh (i) : ∀ᵐ z ∂b.phaseLaw, 0 < t i →
      -(b.defect γ C (-L) z (t i) / t i) ≤ q i z ∧ q i z ≤ b.defect γ C L z (t i) / t i := by
    by_cases h : 0 < t i
    · exact (c.slope_bounds p h he).mono fun _ hx _ => hx.2
    exact ae_of_all _ fun _ h' => False.elim (h h')
  filter_upwards [ae_all_iff.mpr hh] with z hz
  have hlo := ((p.neg.defect_tendsto z).comp ht).neg
  simp only [Pi.neg_apply,neg_neg] at hlo
  exact hlo.squeeze' ((p.defect_tendsto z).comp ht) (hp.mono fun i hi => (hz i hi).1)
    (hp.mono fun i hi => (hz i hi).2)


/-- The simulated backward semigroup differentiates in phase L². -/
theorem Initial.backward_deriv {g l : b.VelL} (he : ⇑g =ᵐ[b.phaseLaw] φ)
    (hl : ⇑l =ᵐ[b.phaseLaw] L) :
    HasDerivWithinAt (fun t => c.backward t g) l (Ici 0) 0 := by
  have := c.probability
  have hset : Ici (0:ℝ) \ {0} = Ioi 0 := by
    ext t
    simp [lt_iff_le_and_ne,ne_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope,hset,tendsto_iff_seq_tendsto]
  intro t ht
  let q := slope (fun u => c.backward u g) 0 ∘ t
  let F := fun i z => ((q i - l) z)^2
  have hv : Tendsto (fun i => ∫ z, F i z ∂b.phaseLaw) atTop
      (𝓝 (∫ _ : Phase E, (0:ℝ) ∂b.phaseLaw)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2*C)^2)
    · exact Eventually.of_forall fun i => ((Lp.memLp (q i-l)).aestronglyMeasurable.pow 2)
    · filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
      filter_upwards [c.slope_bounds p hi he,hl,Lp.coeFn_sub (q i) l] with z hz hz' hd
      change ‖((q i-l) z)^2‖ ≤ (2*C)^2
      rw [hd,Pi.sub_apply,hz',Real.norm_eq_abs,abs_sq]
      have hc := (abs_nonneg _).trans (p.cost z)
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ 2*C),two_mul]
      exact (abs_sub _ _).trans (add_le_add hz.1 (p.cost z))
    · exact integrable_const _
    filter_upwards [c.slope_seq p he ht,hl,ae_all_iff.mpr (fun i => Lp.coeFn_sub (q i) l)]
      with z hz hl' hh
    have hq : Tendsto (fun i => q i z) atTop (𝓝 (L z)) := hz
    have hc : Tendsto (fun i => (q i z - L z)^2) atTop (𝓝 0) := by
      simpa using (hq.sub_const (L z)).pow 2
    apply hc.congr'
    refine Eventually.of_forall fun i => ?_
    dsimp only [F]
    rw [hh i,Pi.sub_apply,hl']
  simp only [integral_zero] at hv
  change Tendsto q atTop (𝓝 l)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hq (i) : (∫ z, F i z ∂b.phaseLaw) = ‖q i - l‖^2 := (square _).symm
  simpa only [hq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hv.sqrt

theorem Initial.weak_probe {g l : b.VelL} (he : ⇑g =ᵐ[b.phaseLaw] φ)
    (hl : ⇑l =ᵐ[b.phaseLaw] L) {a δ t : ℝ} (ha : 0 < a) (hδ : 0 < δ) (ht : 0 < t) :
    ⟪√a • c.velocity a δ t,g⟫ = ⟪c.averaged a δ t,l⟫ := by
  have h := (hasDerivWithinAt_const (0:ℝ) (Ici 0) (c.averaged a δ t)).inner ℝ
    (c.backward_deriv p he hl)
  rw [inner_zero_left,add_zero] at h
  exact ((c.pair_deriv ha hδ ht g).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (h.derivWithin (uniqueDiffWithinAt_Ici 0))

end BPS.Blocks
