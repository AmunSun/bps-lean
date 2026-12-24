module

public import BPS.Mollifier

/-! Pass the Hessian bound to the actual C¹ proposal potential. -/

public section
open Real MeasureTheory Set
open Filter
open scoped ContDiff Topology
namespace BPS.SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f g V : E → ℝ}


theorem compact_integral_limit {F : ℕ → E → ℝ} {K : Set E} (hk : IsCompact K)
    (hF : ∀ n, Continuous (F n)) (hf : Continuous f)
    (hs : ∀ x, x ∉ K → f x = 0 ∧ ∀ i, F i x = 0)
    (hl : ∀ x, Tendsto (fun p : ℕ × E => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, f x)) := by
  have hu : TendstoLocallyUniformly F f atTop := by
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro x
    exact (((hf.tendsto x).comp tendsto_snd).prodMk_nhds (hl x)).mono_right (nhds_le_uniformity _)
  have h := tendstoLocallyUniformly_iff_forall_isCompact.mp hu K hk
  have he (i) : (∫ x, F i x) = ∫ x in K, F i x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => (hs x hx).2 i).symm
  have he' : (∫ x, f x) = ∫ x in K, f x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => (hs x hx).1).symm
  simp_rw [he,he']
  obtain ⟨C,hC⟩ := hk.bddAbove_image hf.continuousOn.norm
  have hb := Metric.tendstoUniformlyOn_iff.mp h 1 one_pos
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C+1)
    (Eventually.of_forall fun n => (hF n).aestronglyMeasurable) ?_ ?_ ?_
  · filter_upwards [hb] with n hn
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    have hc : ‖f x‖ ≤ C := hC (mem_image_of_mem _ hx)
    have he := (norm_sub_norm_le (F n x) (f x)).trans (dist_eq_norm_sub _ _).ge
    rw [dist_comm] at he
    linarith only [hc,he,hn x hx]
  · have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using (hk.measure_lt_top (μ := volume))⟩
    exact integrable_const _
  exact (ae_restrict_mem hk.measurableSet).mono fun _ hx => h.tendsto_at hx

theorem local_formula_limit {κ : ℕ → ContDiffBump (0 : E)}
    (hκ : Tendsto (fun i => (κ i).rOut) atTop (𝓝 0)) (h : ContDiff ℝ 1 V)
    (F : E → ℝ → (E →L[ℝ] ℝ) → ℝ)
    (hc : Continuous (fun p : E × ℝ × (E →L[ℝ] ℝ) => F p.1 p.2.1 p.2.2))
    {K : Set E} (hk : IsCompact K) (hs : ∀ x, x ∉ K → ∀ r A, F x r A = 0) :
    Tendsto (fun i => ∫ x, F x (moll (κ i) V x) (fderiv ℝ (moll (κ i) V) x))
      atTop (𝓝 (∫ x, F x (V x) (fderiv ℝ V x))) := by
  apply compact_integral_limit hk
  · intro n
    have hv := moll_smooth (κ n) h.continuous
    exact hc.comp (continuous_id.prodMk
      (hv.continuous.prodMk (hv.continuous_fderiv (by simp))))
  · exact hc.comp (continuous_id.prodMk (h.continuous.prodMk (h.continuous_fderiv one_ne_zero)))
  · exact fun x hx => ⟨hs x hx _ _,fun _ => hs x hx _ _⟩
  intro x
  exact (hc.tendsto (x,V x,fderiv ℝ V x)).comp (tendsto_snd.prodMk_nhds
    ((moll_limit hκ h.continuous x).prodMk_nhds (moll_diff_limit hκ h x)))


variable {ι : Type*} [Fintype ι]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem zero_part {x : E} (hx : x ∉ tsupport f) (v w : E) :
    part v f x = 0 ∧ part v (part w f) x = 0 := by
  have h : x ∉ tsupport (part w f) := fun hy =>
    hx (tsupport_fderiv_apply_subset ℝ w hy)
  rw [part,part,fderiv_of_notMem_tsupport ℝ hx,fderiv_of_notMem_tsupport ℝ h]
  simp


/-- No second derivative of the potential is assumed. -/
theorem Test.convex_bound (hf : Test f) (hV : ContDiff ℝ 1 V) (hc : ConvexOn ℝ univ V)
    (e : ι → E) :
    (∫ x, hessSq e f x * weight V x) ≤ ∫ x, weightedLap e V f x ^ 2 * weight V x := by
  let r := fun n : ℕ => 1 / ((n : ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  let κ : ℕ → ContDiffBump (0 : E) :=
    fun n => ⟨r n / 2,r n,half_pos (hr n),half_lt_self (hr n)⟩
  have ht : Tendsto (fun i => (κ i).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (i) := (hf.partial (e i)).smooth.continuous
  have hd (i j) := ((hf.partial (e j)).partial (e i)).smooth.continuous
  have h₁ := local_formula_limit ht hV (fun x r _ => hessSq e f x * exp (-r))
    (by unfold hessSq; fun_prop) hf.compact.isCompact (by
      intro x hx r _
      have hz (i j) := (zero_part hx (e i) (e j)).2
      simp [hessSq,hz])
  have h₂ := local_formula_limit ht hV
    (fun x r A => (∑ i, (part (e i) f x * A (e i) - part (e i) (part (e i) f) x))^2 * exp (-r))
    (by fun_prop) hf.compact.isCompact (by
      intro x hx r A
      have hz (i) := zero_part hx (e i) (e i)
      simp [fun i => (hz i).1,fun i => (hz i).2])
  exact le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun n =>
    hf.weighted_bound (moll_smooth (κ n) hV.continuous) (moll_convex (κ n) hV.continuous hc) e)

end BPS.SecondOrder
