module

public import BPS.PerimeterGain

/-! The trace of the horizontal dilation on compact parts of the wall. -/

public section
open MeasureTheory Set Real Filter Metric
open scoped ENNReal Topology

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] (b : Blocks E D)

theorem trace_limit (he : b.ClosedEpi) (y : E) :
    Tendsto (b.A y) (𝓝[>] 0) (𝓝 (b.A y 0)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le (b.grows y le_rfl (le_of_lt ht) (le_of_lt ht))
  intro a ha
  obtain ⟨c,hc,ha'⟩ := exists_between ha
  have hp := (b.nonneg y 0 le_rfl).trans_lt hc
  let F := fun z : E => (z, (0:ℝ)*0 - b.base y - log c)
  have hF : Continuous F := continuous_id.prodMk continuous_const
  let C := {p : E × ℝ | p.1 ∈ b.S ∧ b.h p.1 ≤ p.2}
  have hC : IsClosed (F ⁻¹' C) := (b.epi_isClosed he).preimage hF
  have hn : y ∉ F ⁻¹' C := by
    intro hy
    have h := (b.criterion (w := 0) (δ := 0) hp y y).mpr hy.2
    rw [zero_mul,exp_zero,one_mul] at h
    exact hc.not_ge (h.trans (b.feasible hy.1 y le_rfl (by simp [F])))
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hC.isOpen_compl y hn
  have hsc := b.scales.1
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hsc)] with t ht
  refine lt_of_le_of_lt ?_ ha'
  apply csSup_le (show (b.levels 0 y t).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro q (rfl|⟨z,hz,w,hw,hq,rfl⟩)
  · exact hp.le
  rw [zero_mul,exp_zero,one_mul]
  have hd : ‖y-z‖ ≤ b.scale*t :=
    le_of_sq_le_sq (by linarith [sq_nonneg w]) (mul_nonneg hsc.le ht.1.le)
  have hz' : z ∈ ball y r := by
    rw [mem_ball,dist_comm,dist_eq_norm]
    exact hd.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hsc).mp ht.2)
  by_contra! h
  apply hs hz'
  exact ⟨hz,(b.criterion (w := 0) (δ := 0) hp y z).mp (by simpa using h.le)⟩

theorem trace_shift {x y : E} {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ s/2)
    (hxy : dist x y < b.scale*(s/2)) (hb : b.base y - b.base x ≤ s) :
    b.A x t ≤ exp s * b.A y s := by
  have hp := b.scales.1
  apply csSup_le (show (b.levels 0 x t).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro q (rfl|⟨z,hz,w,hw,hq,rfl⟩)
  · exact mul_nonneg (exp_pos _).le (b.nonneg y s hs.le)
  have hd : ‖x-z‖ ≤ b.scale*t :=
    le_of_sq_le_sq (by linarith [sq_nonneg w]) (mul_nonneg hp.le ht)
  have hzy : ‖y-z‖ ≤ b.scale*s := by
    rw [← dist_eq_norm] at hd ⊢
    linarith [dist_triangle y x z,dist_comm x y,mul_le_mul_of_nonneg_left ht' hp.le]
  rw [zero_mul,exp_zero,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.feasible hz y hs.le hzy) (exp_pos _).le)
  rw [raw,raw,← exp_add,exp_le_exp]
  change -(b.base x+b.h z) ≤ s + -(b.base y+b.h z)
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

@[expose] noncomputable def traceCap (B s : ℝ) (x : E) := min B (exp s * b.A x s)

theorem trace_cap {K : Set E} (hk : IsCompact K)
    (hK : K ⊆ frontier (closure b.S))
    (hfin : ∀ J : Set E, IsCompact J → surface E (frontier (closure b.S) ∩ J) ≠ ⊤)
    {B : ℝ} (hb : ∀ x, b.A x 0 ≤ B) (hb' : 0 ≤ B) (he : b.ClosedEpi) :
    Tendsto (fun s => ∫ x in frontier (closure b.S) ∩ cthickening s K,
        b.traceCap B s x ∂surface E) (𝓝[>] 0)
      (𝓝 (∫ x in K, b.A x 0 ∂surface E)) := by
  let W := fun s => frontier (closure b.S) ∩ cthickening s K
  have hw (s : ℝ) : MeasurableSet (W s) :=
    isClosed_frontier.measurableSet.inter isClosed_cthickening.measurableSet
  have h1 := (integrable_indicator_iff (hw 1)).mpr
    (integrableOn_const (C := B) (hfin _ hk.cthickening))
  have hm (s : ℝ) : Measurable (fun x => b.A x s) :=
    (b.measurable_slice he le_rfl).comp (measurable_id.prodMk measurable_const)
  have hlim : Tendsto (fun s => ∫ x, (W s).indicator (b.traceCap B s) x ∂surface E)
      (𝓝[>] 0) (𝓝 (∫ x, K.indicator (fun y => b.A y 0) x ∂surface E)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ h1 ?_
    · exact Eventually.of_forall (fun s =>
        ((measurable_const.min (measurable_const.mul (hm s))).indicator (hw s)).aestronglyMeasurable)
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ W s
      · have hx' : x ∈ W 1 := ⟨hx.1,cthickening_mono hs.2 _ hx.2⟩
        have hn : 0 ≤ b.traceCap B s x :=
          le_min hb' (mul_nonneg (exp_pos _).le (b.nonneg x s hs.1.le))
        rw [indicator_of_mem hx,indicator_of_mem hx',Real.norm_eq_abs,abs_of_nonneg hn]
        exact min_le_left _ _
      rw [indicator_of_notMem hx,norm_zero]
      by_cases hx' : x ∈ W 1 <;> simp [hx',hb']
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ K
    · have hi : Tendsto (fun s => b.traceCap B s x) (𝓝[>] 0) (𝓝 (b.A x 0)) := by
        have hs := ((continuous_exp.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto).mul
          (b.trace_limit he x)
        simpa [traceCap,min_eq_right (hb x)] using ((tendsto_const_nhds (x := B)).min hs)
      rw [indicator_of_mem hx]
      exact hi.congr' (Eventually.of_forall fun s =>
        (indicator_of_mem (show x ∈ W s from ⟨hK hx,self_subset_cthickening K hx⟩) _).symm)
    have hx' : x ∉ closure K := by rwa [hk.isClosed.closure_eq]
    rw [indicator_of_notMem hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_notMem_cthickening_of_infEDist_pos hx').filter_mono
      nhdsWithin_le_nhds] with s hs
    exact (indicator_of_notMem (show x ∉ W s from fun h => hs h.2) _).symm
  simp_rw [integral_indicator (hw _),integral_indicator hk.measurableSet] at hlim
  exact hlim

end BPS.Blocks
