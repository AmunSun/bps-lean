module

public import BPS.Composition
public import BPS.GraphLimit

/-! Strong continuity and differentiability of the averaged simulated density. -/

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

theorem Initial.dist_bound (g : b.VelL) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (c.evolve t g) (c.evolve u g) ≤ dist (c.evolve |t-u| g) g := by
  have h (s r : ℝ) (hs : 0 ≤ s) (hr : s ≤ r) :
      dist (c.evolve r g) (c.evolve s g) ≤ dist (c.evolve (r-s) g) g := by
    have he := c.semigroup (sub_nonneg.mpr hr) hs g
    rw [sub_add_cancel] at he
    rw [he,dist_eq_norm_sub,← map_sub,dist_eq_norm_sub]
    exact c.contraction _ _
  rcases le_total u t with h' | h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    exact h u t hu h'
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h'),dist_comm]
  exact h t u ht h'

theorem Initial.strong (g : b.VelL) : Continuous (fun t => c.evolve t g) := by
  have hc : ContinuousOn (fun t => c.evolve t g) (Ici 0) := by
    intro u hu
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hδ : Tendsto (fun t : ℝ => |t-u|) (nhdsWithin u (Ici 0)) (𝓝 0) := by
      simpa using ((show Continuous (fun t : ℝ => |t-u|) by fun_prop).tendsto u).mono_left
        (nhdsWithin_le_nhds (s := Ici 0))
    filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp
      ((c.strong_zero g).comp hδ) ε he] with t ht h
    exact (c.dist_bound g ht hu).trans_lt h
  have hmax : Continuous (fun t : ℝ => c.evolve (max t 0) g) :=
    hc.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have he (t : ℝ) : c.evolve (max t 0) g = c.evolve t g := by
    have h : c.read (max t 0) = c.read t := by
      have hh : (⟨max (max t 0) 0,le_max_right _ _⟩ : Ici (0:ℝ)) =
          ⟨max t 0,le_max_right _ _⟩ := Subtype.ext (max_eq_left (le_max_right _ _))
      exact congrArg (fun u : Ici (0:ℝ) =>
        fun w => ((b.simulate ρ (stdGaussian E) c.positive u.2).last w).1) hh
    have he : push (c.read_map (max t 0)) = push (c.read_map t) := by congr 1
    rw [Initial.evolve,Initial.evolve,he]
  simpa only [he] using hmax

theorem Initial.shift_mean {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (g : b.VelL) :
    c.evolve s (c.mean δ g) = δ⁻¹ • ∫ u in s..δ+s, c.evolve u g := by
  apply ext_inner_right ℝ
  intro f
  rw [c.backward_pair,c.mean_pair,real_inner_smul_left]
  have he : (∫ u, ⟪c.evolve (δ*u) g,c.backward s f⟫ ∂Stream.uniform) =
      ∫ u in (0:ℝ)..1, ⟪c.evolve (δ*u+s) g,f⟫ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    rw [← c.backward_pair,c.semigroup (mul_nonneg hδ.le hu.1.le) hs]
  rw [he,intervalIntegral.integral_comp_mul_add (fun v => ⟪c.evolve v g,f⟫) hδ.ne',
    mul_zero,mul_one,zero_add,smul_eq_mul]
  congr 1

  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_left hδ.le),
    intervalIntegral.integral_of_le (le_add_of_nonneg_left hδ.le)]
  simp_rw [real_inner_comm f _]
  have hi : IntegrableOn (fun t => c.evolve t g) (Ioc s (δ+s)) :=
    (c.strong g).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact integral_inner (𝕜 := ℝ) hi f


theorem Initial.shift_deriv {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (g : b.VelL) :
    HasDerivAt (fun u => c.evolve u (c.mean δ g))
      (δ⁻¹ • (c.evolve (δ+s) g - c.evolve s g)) s := by
  let F := fun t => c.evolve t g
  let A := fun t => ∫ u in (0:ℝ)..t, F u
  have hc : Continuous F := c.strong g
  have hd (t) : HasDerivAt A (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h : HasDerivAt (fun u => A (δ+u)) (F (δ+s)) s := by
    have hv : HasDerivAt (fun u : ℝ => δ+u) 1 s := (hasDerivAt_id' s).const_add δ
    simpa only [Function.comp_def,one_smul] using (hd (δ+s)).scomp_of_eq s hv rfl
  refine ((h.sub (hd s)).const_smul δ⁻¹).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with u hu
  rw [c.shift_mean hδ (le_of_lt hu)]
  have he : A u + (∫ t in u..δ+u, F t) = A (δ+u) :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  change δ⁻¹ • (∫ t in u..δ+u, F t) = δ⁻¹ • (A (δ+u) - A u)
  rw [← he,add_sub_cancel_left]

/-- Time derivative in the normalized clock of the energy argument. -/
@[expose] noncomputable def Initial.velocity (c : b.Initial ρ γ) (a δ t : ℝ) : b.VelL :=
  (1/√a) • δ⁻¹ • (c.psi (δ+t/√a) - c.psi (t/√a))

theorem Initial.averaged_deriv {a δ t : ℝ} (ha : 0 < a) (hδ : 0 < δ) (ht : 0 < t) :
    HasDerivAt (c.averaged a δ) (c.velocity a δ t) t := by
  have hv := (hasDerivAt_id' t).div_const (√a)
  exact (c.shift_deriv hδ (div_pos ht (sqrt_pos.mpr ha))
    (lift b.position_map c.base)).scomp_of_eq t hv rfl

/-- The physical-time forward generator of the time-averaged density. -/
theorem Initial.forward_deriv {a δ t : ℝ} (ha : 0 < a) (hδ : 0 < δ) (ht : 0 < t) :
    HasDerivWithinAt (fun h => c.evolve h (c.averaged a δ t))
      (√a • c.velocity a δ t) (Ici 0) 0 := by
  have hs := sqrt_pos.mpr ha
  have hv : HasDerivAt (fun h : ℝ => t + √a*h) (√a) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (√a)).const_add t
  have hh := (c.averaged_deriv ha hδ ht).scomp_of_eq 0 hv (by simp)
  apply hh.hasDerivWithinAt.congr_of_mem _ (mem_Ici.mpr le_rfl)
  intro h hh'
  change c.evolve h _ = c.averaged a δ (t+√a*h)
  rw [Initial.averaged,Initial.averaged,add_div,mul_div_cancel_left₀ _ hs.ne',
    c.semigroup (div_pos ht hs).le hh']

theorem Initial.pair_deriv {a δ t : ℝ} (ha : 0 < a) (hδ : 0 < δ) (ht : 0 < t)
    (φ : b.VelL) :
    HasDerivWithinAt (fun h => ⟪c.averaged a δ t,c.backward h φ⟫)
      ⟪√a • c.velocity a δ t,φ⟫ (Ici 0) 0 := by
  simp_rw [← c.backward_pair]
  simpa only [inner_zero_right,zero_add] using
    (c.forward_deriv ha hδ ht).inner ℝ (hasDerivWithinAt_const _ _ φ)

@[expose] def Initial.pairs (c : b.Initial ρ γ) (a d : ℝ) : Prop :=
  let _ := c.probability
  ∀ δ : ℝ, 0 < δ → ∀ t : ℝ, 0 < t →
    Nonempty (b.CorePairs a d (c.averaged a δ t) (c.velocity a δ t))

theorem Initial.core_of_pairs {a d : ℝ} (ha : 0 < a) (hp : c.pairs a d) : c.core a d :=
  fun δ hδ t ht => ⟨_,c.averaged_deriv ha hδ ht,hp δ hδ t ht⟩

end BPS.Blocks
