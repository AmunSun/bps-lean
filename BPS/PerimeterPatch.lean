module

public import BPS.PerimeterTrace
public import BPS.PerimeterCross

/-!
The excess mass over an open neighborhood of a compact wall patch.
The neighborhood is chosen before the dilation parameter. The interior
cost of translation tends to zero with its volume, and the surface cost
converges to the integral of the original trace.
-/

public section
open MeasureTheory Set Real Filter Metric
open scoped ENNReal Topology

namespace BPS.Perimeter

theorem short_time {X Y Z C L ε : ℝ}
    (hx : 0 ≤ X)
    (h : |C| *X + L*Y < L*Z + ε) :
    ∀ᶠ t in 𝓝[>] 0, exp (t*C)*(X+t*L*Y)-X ≤ t*(L*Z+ε) := by
  have hlim : Tendsto (fun t => exp (t*C) * (|C| *X + L*Y))
      (𝓝[>] 0) (𝓝 (|C| *X + L*Y)) := by
    simpa using (show Continuous (fun t => exp (t*C) * (|C| *X + L*Y)) by
      fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds h)] with t ht hb
  have ht' : 0 < t := ht
  have h' := mul_le_mul_of_nonneg_left (add_one_le_exp (-(t*C))) (exp_pos (t*C)).le
  rw [mul_add,← exp_add,add_neg_cancel,exp_zero] at h'
  have h1 : exp (t*C) - 1 ≤ t*exp (t*C)*|C| := by
    linarith only [h',mul_le_mul_of_nonneg_left (le_abs_self C)
      (mul_nonneg ht'.le (exp_pos (t*C)).le)]
  have h2 : exp (t*C) * (|C| *X + L*Y) < L*Z+ε := hb
  linarith only [mul_le_mul_of_nonneg_right h1 hx,mul_lt_mul_of_pos_left h2 ht']

end BPS.Perimeter

namespace BPS.Blocks
open BPS.Perimeter

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ E]
    (b : Blocks E D)

theorem common_cone {y : E} {L : ℝ} (hc : Cone b.S L y) :
    ∃ (u : E) (r ρ G H : ℝ), ‖u‖ = 1 ∧ 0 < r ∧ 0 < ρ ∧
      ∀ x ∈ ball y ρ, b.base (x-r • (L • u)) ≤ G ∧ x-r • (L • u) ∈ interior b.S ∧
        ∀ w, ‖w-(x-r • (L • u))‖ ≤ r → w ∈ b.S ∧ b.h w ≤ H := by
  obtain ⟨u,r,hu,hr,h⟩ := hc
  let J := closedBall (y-r • (L • u)) r
  have hj : IsCompact J := isCompact_closedBall _ _
  have hj' : J ⊆ interior b.S := by
    intro x hx
    apply h x
    rwa [← dist_eq_norm]
  obtain ⟨ρ,hρ,h₀⟩ := hj.exists_cthickening_subset_open isOpen_interior hj'
  have hf : Continuous b.base := b.base_convex.locallyLipschitz.continuous
  obtain ⟨G,hG⟩ := (hj.cthickening (r := ρ)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨H,hH⟩ := hj.cthickening.exists_bound_of_continuousOn
    (b.convex.continuousOn_interior.mono h₀)
  refine ⟨u,r,ρ,G,H,hu,hr,hρ,?_⟩
  intro x hx
  have hm (w : E) (hw : ‖w-(x-r • (L • u))‖ ≤ r) :
      w ∈ cthickening ρ J := by
    apply mem_cthickening_of_dist_le _ (w-(x-y)) _ _
    · unfold J
      rw [mem_closedBall,dist_eq_norm,
        show w-(x-y)-(y-r • (L • u)) = w-(x-r • (L • u)) by abel]
      exact hw
    rw [dist_eq_norm,sub_sub_cancel,← dist_eq_norm]
    exact (mem_ball.mp hx).le
  have hx' := hm (x-r • (L • u)) (by simpa using hr.le)
  refine ⟨(le_norm_self _).trans (hG _ hx'),h₀ hx',?_⟩
  intro w hw
  exact ⟨interior_subset (h₀ (hm w hw)),(le_norm_self _).trans (hH w (hm w hw))⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem small_tube {K : Set E} (hk : IsCompact K) (hK : K ⊆ frontier (closure b.S))
    (hi : Integrable (fun x => b.A x 0)) :
    Tendsto (fun d => ∫ x in thickening d K, b.A x 0) (𝓝[>] 0) (𝓝 0) := by
  have hn := measure_mono_null hK (b.convex.1.closure.addHaar_frontier volume)
  have ht := tendsto_measure_thickening_of_isClosed (μ := volume)
    ⟨1,zero_lt_one,(measure_mono (thickening_subset_cthickening _ _)).trans_lt
      hk.cthickening.measure_lt_top |>.ne⟩ hk.isClosed
  rw [hn] at ht
  exact hi.tendsto_setIntegral_nhds_zero (s := fun d => thickening d K) ht

omit [MeasurableSpace E] [BorelSpace E] in
theorem patch_points {K : Set E} {u : E} {s : ℝ} (hs : 0 < s) (hu : ‖u‖ = 1)
    (hk : IsCompact K) (hK : K ⊆ frontier (closure b.S))
    (hd : ∀ z ∈ K, ∃ d : ℝ, 0 < d ∧ z - d • u ∈ interior b.S) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, ∃ a : ℝ, x-a • u ∈ frontier (closure b.S) ∩ cthickening s K ∧
      ∀ t : ℝ, 0 < t → t ≤ s/2 → b.A x t ≤ exp s * b.A (x-a • u) s := by
  have hf : Continuous b.base := b.base_convex.locallyLipschitz.continuous
  obtain ⟨d,hd',hm⟩ := uniformContinuousOn_iff.mp
    ((hk.cthickening (r := s)).uniformContinuousOn_of_continuous hf.continuousOn) s hs
  obtain ⟨V,hv,hkv,hp⟩ := cross b.convex.1 hu hk hK hd
    (show 0 < min d (min (s/2) (b.scale*(s/2))) by have := b.scales.1; positivity)
  refine ⟨V ∩ thickening (s/2) K,hv.inter isOpen_thickening,
    subset_inter hkv (self_subset_thickening (by positivity) K),?_⟩
  intro x hx
  obtain ⟨a,ha,ha'⟩ := hp x hx.1
  rw [lt_min_iff,lt_min_iff] at ha
  have he : dist x (x-a • u) = |a| := by
    rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,hu,mul_one]
  obtain ⟨z,hz,hz'⟩ := mem_thickening_iff.mp hx.2
  have hx' : x ∈ cthickening s K := mem_cthickening_of_dist_le _ _ _ _ hz (by linarith)
  have hy' : x-a • u ∈ cthickening s K := mem_cthickening_of_dist_le _ _ _ _ hz
    (by linarith [dist_triangle (x-a • u) x z,dist_comm (x-a • u) x,ha.2.1])
  have h := hm _ hy' _ hx' (by rw [dist_comm,he]; exact ha.1)
  rw [Real.dist_eq] at h
  refine ⟨a,⟨ha',hy'⟩,fun t ht hts => b.trace_shift hs ht.le hts ?_ ?_⟩
  · rw [he]; exact ha.2.2
  exact (le_abs_self _).trans h.le

theorem patch_gain (he : b.ClosedEpi) (hz : 0 < ∫ x, b.A x 0) {M : ℝ}
    (hmin : ∀ y ∈ b.S, M ≤ b.base y + b.h y)
    {L : ℝ} (hL : 1 < L) {y : E} (_hy : y ∈ frontier (closure b.S))
    (hc : Cone b.S L y)
    (hfin : ∀ J : Set E, IsCompact J → surface E (frontier (closure b.S) ∩ J) ≠ ⊤) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ K, IsCompact K → K ⊆ frontier (closure b.S) ∩ ball y ρ →
      ∀ ε : ℝ, 0 < ε → ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ∀ᶠ t in 𝓝[>] 0,
      (∫ x in U, b.A x t) - (∫ x in U, b.A x 0) ≤
        t * (b.scale*L*(∫ x in K, b.A x 0 ∂surface E) + ε) := by
  obtain ⟨u,r,ρ,G,H,hu,hr,hρ,h⟩ := b.common_cone hc
  refine ⟨ρ,hρ,?_⟩
  intro K hk hK ε hε
  have hk' : K ⊆ frontier (closure b.S) := hK.trans inter_subset_left
  have hL' : 0 < L := by linarith
  have hp := b.scales.1
  have hi := b.finite he hz hmin
  let B := exp (1-M)
  let C := 2*b.scale/r * |G+H-M|
  let Z := ∫ x in K, b.A x 0 ∂surface E
  have hb : ∀ x, b.A x 0 ≤ B := by
    intro x
    rw [target]
    split
    next hx =>
      change exp (-(b.base x+b.h x)) ≤ exp (1-M)
      exact exp_le_exp.mpr (by linarith [hmin x hx])
    exact (exp_pos _).le
  have htr := (b.trace_cap hk hk' hfin hb (exp_pos _).le he).const_mul (b.scale*L)
  obtain ⟨s,hs,hs'⟩ := (Eventually.and (Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)) (htr.eventually (gt_mem_nhds
    (show b.scale*L*Z < b.scale*L*Z + ε/2 by linarith)))).exists
  have hs0 : 0 < s := hs.1
  let W := frontier (closure b.S) ∩ cthickening s K
  let Y := ∫ x in W, b.traceCap B s x ∂surface E
  have hY : b.scale*L*Y < b.scale*L*Z + ε/2 := hs'
  have hd (z) (ha : z ∈ K) : ∃ d : ℝ, 0 < d ∧ z - d • u ∈ interior b.S :=
    ⟨r*L,mul_pos hr hL',by rw [mul_smul]; exact (h z (hK ha).2).2.1⟩
  obtain ⟨V,hv,hkv,hv'⟩ := b.patch_points hs0 hu hk hk' hd
  obtain ⟨δ,hδ,hvδ⟩ := hk.exists_thickening_subset_open (hv.inter isOpen_ball)
    (subset_inter hkv (hK.trans inter_subset_right))
  have hxlim := (b.small_tube hk hk' (hi 0 le_rfl)).const_mul |C|
  rw [mul_zero] at hxlim
  obtain ⟨d,hd',hX⟩ := (Eventually.and (Ioc_mem_nhdsGT hδ)
    (hxlim.eventually (gt_mem_nhds (half_pos hε)))).exists
  let U := thickening d K
  let X := ∫ x in U, b.A x 0
  have hu' : U ⊆ V ∩ ball y ρ := (thickening_mono hd'.2 _).trans hvδ
  have hU : IsOpen U := isOpen_thickening
  have hX' : 0 ≤ X := integral_nonneg (fun x => b.nonneg x _ le_rfl)
  have hXY : |C| * X + b.scale*L*Y < b.scale*L*Z + ε := by
    have h' : |C| * X < ε/2 := hX
    linarith
  have hmn : Measurable (fun x => b.A x s) :=
    (b.measurable_slice he le_rfl).comp (measurable_id.prodMk measurable_const)
  have hme : Measurable (b.traceCap B s) := measurable_const.min (measurable_const.mul hmn)
  have hgn : ∀ x, 0 ≤ b.traceCap B s x := fun x =>
    le_min (exp_pos _).le (mul_nonneg (exp_pos _).le (b.nonneg x _ hs0.le))
  have gi : IntegrableOn (b.traceCap B s) W (surface E) := by
    refine (integrableOn_const (C := B) (hfin _ hk.cthickening)).mono'
      hme.aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hgn x)]
    exact min_le_left _ _
  have hC : Tendsto (fun t => t*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t*C) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  refine ⟨U,hU,self_subset_thickening hd'.1 _,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (half_pos hs0),Ioc_mem_nhdsGT (div_pos (half_pos hr) hp),
    hC.eventually (gt_mem_nhds zero_lt_one),short_time hX' hXY] with t ht ht' htC htime
  have hts : b.scale*t ≤ r/2 := by rw [mul_comm]; exact (le_div_iff₀ hp).mp ht'.2
  have hce : (2*b.scale*t/r) * |G+H-M| = t*C := by unfold C; ring
  have hb' (x) (hx : x ∈ U) (w) (hw : ‖w-(x-r • (L • u))‖ ≤ r) :=
    (h _ (hu' hx).2).2.2 w hw
  have hg' (x) (hx : x ∈ U) := (h _ (hu' hx).2).1
  have hw (x) (hx : x ∈ U) :
      ∃ a : ℝ, x-a • u ∈ W ∧ b.A x t ≤ b.traceCap B s (x-a • u) := by
    obtain ⟨a,ha,h'⟩ := hv' x (hu' hx).1
    refine ⟨a,ha,le_min ?_ (h' t ht.1 ht.2)⟩
    have hi' := b.inward_shift hr ht.1 hts (hb' x hx) (hg' x hx) hmin
    rw [hce] at hi'
    refine hi'.trans ?_
    rw [target]
    split
    next hy =>
      have htC' : t*C < 1 := htC
      unfold raw B
      unfold base at hmin
      rw [← exp_add,exp_le_exp]
      linarith only [htC',hmin _ hy]
    rw [mul_zero]
    exact (exp_pos _).le
  have hg := b.boundary_gain hu hL'.le hr ht.1 hts he hz hmin hU.measurableSet
    hb' hg' gi hgn hw
  rw [hce,show b.scale*t*L = t*(b.scale*L) by ring] at hg
  exact (sub_le_sub hg (le_refl X)).trans htime

end BPS.Blocks
