module

public import BPS.PhaseCoreDomain
public import BPS.PhaseCoreTransfer

/-! Local graph approximation for the distributional BPS adjoint.
The second coordinate may have a noncompact refreshment tail. -/

public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

open Flow Weighted ContinuousLinearMap

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem phaseCut_cover {φ : Phase E → ℝ} (hk : HasCompactSupport φ) :
    ∃ n, ∀ z, φ z ≠ 0 → phaseCut n z = 1 := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Phase E)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*R)
  refine ⟨n,fun z hz => ?_⟩
  have he := hR (subset_closure (show z ∈ Function.support φ from hz))
  rw [Metric.mem_closedBall,dist_zero_right] at he
  have hs : ‖phaseScale n • z‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (phaseScale_pos n),phaseScale,one_div,
      inv_mul_le_iff₀ (by positivity)]
    linarith
  rw [Prod.norm_def,max_le_iff] at hs
  apply phaseProfile.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change _ ≤ (1:ℝ)
  nlinarith [sq_le_sq' (show -(1/2:ℝ) ≤ ‖(phaseScale n • z).1‖ by
    linarith [norm_nonneg (phaseScale n • z).1]) hs.1,
    sq_le_sq' (show -(1/2:ℝ) ≤ ‖(phaseScale n • z).2‖ by
    linarith [norm_nonneg (phaseScale n • z).2]) hs.2]

variable {b} {γ : ℝ}

theorem phaseWeak_unique [IsProbabilityMeasure (law volume b.U)]
    {x v w : b.VelL} (hv : b.PhaseWeak γ x v) (hw : b.PhaseWeak γ x w) : v = w := by
  apply ext_inner_right ℝ
  intro u
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp
    (Lp.dense_hasCompactSupport_contDiff (p := 2) (by norm_num) u)
  have he (n : ℕ) : ⟪v,g n⟫ = ⟪w,g n⟫ := by
    obtain ⟨φ,hφ,hk,hf⟩ := hg n
    have hf' := hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    obtain ⟨B,C,p⟩ := b.compact_probe γ hf' hk
    have hL : MemLp (b.generator γ φ) 2 b.phaseLaw := MemLp.of_bound p.gen.aestronglyMeasurable C
      (ae_of_all _ p.cost)
    have hp : b.PhaseTest γ (g n) (hL.toLp _) := ⟨φ,hf',hk,hφ,hL.coeFn_toLp⟩
    rw [hv _ _ hp,hw _ _ hp]
  exact tendsto_nhds_unique (tendsto_const_nhds.inner ht)
    ((tendsto_const_nhds.inner ht).congr (fun n => (he n).symm))

theorem phaseWeak_limit {x v : b.VelL} {g h : ℕ → b.VelL}
    (hg : Tendsto g atTop (𝓝 x)) (hh : Tendsto h atTop (𝓝 v))
    (hw : ∀ n, b.PhaseWeak γ (g n) (h n)) : b.PhaseWeak γ x v := by
  intro u w hp
  exact tendsto_nhds_unique (hh.inner tendsto_const_nhds)
    ((hg.inner tendsto_const_nhds).congr (fun n => (hw n u w hp).symm))

theorem compact_smoothing [IsProbabilityMeasure (law volume b.U)]
    (hz : 0 < ∫ x, b.U x) (γ : ℝ) : b.compactSmoothing γ := by
  rintro x v hx ⟨φ,hk,he⟩
  obtain ⟨n,hn⟩ := phaseCut_cover hk
  let w := fun z => phaseCut n z / b.phaseWeight z
  have hw : ContDiff ℝ 1 w := ((phaseCut_smooth n).of_le (by simp)).div
    b.phaseWeight_c1 (fun z => (weight_pos hz z).ne')
  have hwk : HasCompactSupport w := by
    unfold w
    simp_rw [div_eq_mul_inv]
    exact (phaseCut_compact n).mul_right
  have hwt (z : Phase E) : w (b.turn z) = w z := by
    unfold w
    rw [b.phaseCut_turn]
    rfl
  obtain ⟨B,L,hB,hL⟩ := free_to_phase hz γ hw hwk hwt
  obtain ⟨A,J,hA,hJ⟩ := phase_to_free hz γ n
  let u := adjoint B x
  let d := adjoint B v - adjoint L x
  have hu : FreeWeak u d := by
    intro g h hgh
    have h' := hx _ _ (hL g h hgh)
    unfold u d
    rw [inner_sub_left,adjoint_inner_left,adjoint_inner_left,adjoint_inner_left,h',
      inner_add_right,add_sub_cancel_right]
  have hxu : A u = x := by
    apply Lp.ext
    apply (phase_ae hz).mpr
    filter_upwards [hA u,hB x,(phase_ae hz).mp he] with z h1 h2 h3
    unfold u at *
    rw [h1,h2,h3]
    unfold w
    rw [mul_div_cancel₀ _ (weight_pos hz z).ne']
    by_cases h : φ z = 0
    · simp [h]
    simp [hn z h]
  let F := fun p : FreeL E × FreeL E => adjoint J p.1 - A p.2
  have hs (p : FreeL E × FreeL E) (hp : p ∈ freeCore E) :
      (A p.1,F p) ∈ b.smoothGraph γ := by
    obtain ⟨ψ,hf,hl,hg,hd⟩ := (show FreeTest ∞ p.1 p.2 from hp)
    refine ⟨?_,phaseCut n*ψ,(phaseCut_smooth n).mul hf,hl.mul_left,(phase_ae hz).mpr ?_⟩
    · intro g h ht
      have hi := free_test_ibp (show FreeTest 1 p.1 p.2 from
        ⟨ψ,hf.of_le (by simp),hl,hg,hd⟩) (hJ g h ht)
      rw [inner_sub_right,real_inner_comm p.2,adjoint_inner_right,adjoint_inner_right] at hi
      change ⟪adjoint J p.1 - A p.2,g⟫ = ⟪A p.1,h⟫
      rw [inner_sub_left,adjoint_inner_left]
      linarith
    exact (hA p.1).trans (hg.mono fun z h => by simp [h])
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp (free_closure hu)
  have ht₁ : Tendsto (fun i => A (p i).1) atTop (𝓝 x) := by
    rw [← hxu]
    exact (A.continuous.tendsto _).comp (continuous_fst.continuousAt.tendsto.comp ht)
  have ht₂ : Tendsto (fun i => F (p i)) atTop (𝓝 (F (u,-d))) :=
    (show Continuous F by unfold F; fun_prop).tendsto _ |>.comp ht
  have hv := phaseWeak_unique (phaseWeak_limit ht₁ ht₂ (fun i => (hs _ (hp i)).1)) hx
  rw [hv] at ht₂
  exact mem_closure_iff_seq_limit.mpr ⟨_,fun i => hs _ (hp i),ht₁.prodMk_nhds ht₂⟩

/-- Smooth compact centered graph approximants for the actual averaged
density and its normalized-time derivative. No graph-density hypothesis. -/
theorem Initial.smooth_phase {ρ : Measure E} [IsProbabilityMeasure ρ] (c : b.Initial ρ γ)
    {a δ t : ℝ} (ha : 0 < a) (hδ : 0 < δ) (ht : 0 < t) :
    ∃ g G : ℕ → b.VelL, (∀ n, (g n,Real.sqrt a • G n) ∈ b.smoothGraph γ) ∧
      (∀ n, (∫ z, g n z ∂b.phaseLaw) = 0) ∧
      Tendsto g atTop (𝓝 (c.averaged a δ t)) ∧
      Tendsto G atTop (𝓝 (c.velocity a δ t)) := by
  have := c.probability
  exact c.smooth_phase_of_compact ha hδ ht (compact_smoothing c.mass γ)

end BPS.Blocks
