module

public import BPS.PhaseCoreCut

/-! Multipliers on the stationary phase space, including the
commutator with Gaussian refresh. -/

public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

open Flow Weighted

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

@[expose] noncomputable def phaseMul (w : X → ℝ) (x : Space μ) : Space μ :=
  by
    classical
    exact if h : MemLp (fun z => w z * x z) 2 μ then h.toLp _ else 0

theorem phaseMul_eq {w : X → ℝ} (hm : Measurable w)
    {C : ℝ} (hc : ∀ z, ‖w z‖ ≤ C) (x : Space μ) :
    ⇑(phaseMul w x) =ᵐ[μ] fun z => w z * x z := by
  have h : MemLp (fun z => w z * x z) 2 μ := by
    apply ((Lp.memLp x).const_mul C).of_le (hm.aestronglyMeasurable.mul (Lp.memLp x).aestronglyMeasurable)
    refine ae_of_all _ fun z => ?_
    rw [Pi.mul_apply,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((hc z).trans (Real.le_norm_self C)) (norm_nonneg _)
  simp only [phaseMul,h,↓reduceDIte]
  exact h.coeFn_toLp

theorem phaseMul_pair {w : X → ℝ} (hm : Measurable w)
    {C : ℝ} (hc : ∀ z, ‖w z‖ ≤ C) (x y : Space μ) :
    ⟪phaseMul w x,y⟫ = ⟪x,phaseMul w y⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [phaseMul_eq hm hc x,phaseMul_eq hm hc y] with z hx hy
  rw [hx,hy,Real.inner_apply,Real.inner_apply]
  ring

theorem phaseMul_limit {w : ℕ → X → ℝ} (hm : ∀ n, Measurable (w n))
    {C : ℝ} (hc : ∀ n z, ‖w n z‖ ≤ C) {k : ℝ}
    (ht : ∀ z, Tendsto (fun n => w n z) atTop (𝓝 k)) (x : Space μ) :
    Tendsto (fun n => phaseMul (w n) x) atTop (𝓝 (k • x)) := by
  let F := fun n z => ((w n z - k) * x z)^2
  have hi := (Lp.memLp x).integrable_sq.const_mul ((C+|k|)^2)
  have hu : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => (C+|k|)^2*(x z)^2)
      (fun n => ((((hm n).sub measurable_const).aestronglyMeasurable.mul
        (Lp.memLp x).aestronglyMeasurable).pow 2)) hi ?_ ?_
    · intro n
      refine ae_of_all _ fun z => ?_
      unfold F
      rw [Real.norm_eq_abs,abs_sq,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply sq_le_sq.mpr
      exact (abs_sub _ _).trans ((add_le_add_left (hc n z) _).trans (le_abs_self _))
    refine ae_of_all _ fun z => ?_
    simpa [F] using (((ht z).sub_const k).mul_const (x z)).pow 2
  have he (n) : (∫ z, F n z ∂μ) = ‖phaseMul (w n) x - k • x‖^2 := by
    rw [square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (phaseMul (w n) x) (k • x),Lp.coeFn_smul k x,
      phaseMul_eq (hm n) (hc n) x] with z hd hs hh
    simp only [F,hd,Pi.sub_apply,hs,Pi.smul_apply,hh,smul_eq_mul,sub_mul]
  simp only [integral_zero] at hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [he,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hu.sqrt

end

@[expose] noncomputable def phasePi : b.VelL →L[ℝ] b.VelL :=
  (lift b.position_map).toContinuousLinearMap.comp (push b.position_map)

omit [CompleteSpace D] in
theorem phasePi_pair (x y : b.VelL) :
    ⟪b.phasePi x,y⟫ = ⟪x,b.phasePi y⟫ := by
  rw [phasePi,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_right]
  rfl

@[expose] noncomputable def phaseCorrection (γ : ℝ) (x v : b.VelL) (n : ℕ) : b.VelL :=
  phaseMul (phaseCut n) v - phaseMul (flightD (phaseCut n)) x +
  γ • (b.phasePi (phaseMul (phaseCut n) x) - phaseMul (phaseCut n) (b.phasePi x))

omit [CompleteSpace D] in
theorem phaseCut_meas (n : ℕ) : Measurable (phaseCut (E := E) n) :=
  (phaseCut_smooth n).continuous.measurable

omit [CompleteSpace D] in
theorem phaseCut_flight_meas (n : ℕ) : Measurable (flightD (phaseCut (E := E) n)) :=
  (((phaseCut_smooth n).continuous_fderiv (by simp)).clm_apply
    (continuous_snd.prodMk continuous_const)).measurable

omit [CompleteSpace D] in
theorem phaseCut_L2 (x : b.VelL) :
    Tendsto (fun n => phaseMul (phaseCut n) x) atTop (𝓝 x) := by
  simpa only [one_smul] using phaseMul_limit phaseCut_meas phaseCut_le
    (fun z => (phaseCut_limit z).1) x

omit [CompleteSpace D] in
theorem phaseCorrection_limit (γ : ℝ) (x v : b.VelL) :
    Tendsto (b.phaseCorrection γ x v) atTop (𝓝 v) := by
  obtain ⟨C,hC⟩ := phaseCut_uniform (E := E)
  have hu := phaseMul_limit phaseCut_flight_meas hC (fun z => (phaseCut_limit z).2) x
  have h := ((b.phasePi.continuous.tendsto x).comp (b.phaseCut_L2 x)).sub
    (b.phaseCut_L2 (b.phasePi x))
  unfold phaseCorrection
  simpa only [zero_smul,sub_zero,sub_self,smul_zero,add_zero,Function.comp_def] using
    ((b.phaseCut_L2 v).sub hu).add (h.const_smul γ)

end BPS.Blocks
