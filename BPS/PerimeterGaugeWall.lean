module

public import BPS.PerimeterGaugeChart

/-! The radial parametrization covers a relative neighborhood of every wall point. -/

public section
open MeasureTheory Set Filter Submodule
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace BPS.Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem wall_data {C : Set E} {c : E} (hc : Convex ℝ C) (hi : c ∈ interior C) :
    let f := gauge ((fun y => c + y) ⁻¹' C)
    (∃ K : ℝ≥0, LipschitzWith K f) ∧ ∀ x ∈ frontier (closure C), f (x-c) = 1 := by
  let S := (fun y => c + y) ⁻¹' C
  have hs : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change c + (a • x + b • y) ∈ C
    rw [show c + (a • x + b • y) = a • (c+x) + b • (c+y) by
      rw [smul_add,smul_add]
      calc
        _ = (a+b) • c + (a • x + b • y) := by rw [hab,one_smul]
        _ = _ := by module]
    exact hc hx hy ha hb hab
  have h0 : S ∈ 𝓝 (0:E) := by
    have ht : Tendsto (fun y => c+y) (𝓝 (0:E)) (𝓝 c) := by
      simpa only [Pi.add_def,add_zero] using (continuous_const.add continuous_id : Continuous (fun y => c+y)).tendsto (0:E)
    exact ht (mem_interior_iff_mem_nhds.mp hi)
  refine ⟨hs.lipschitz_gauge h0, fun x hx => ?_⟩
  apply (gauge_eq_one_iff_mem_frontier hs h0).mpr
  apply (isOpenMap_add_left c).preimage_frontier_subset_frontier_preimage
  change c + (x-c) ∈ frontier C
  rw [show c + (x-c) = x by abel]
  exact frontier_closure_subset hx

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem wall_cover {c x u : E} {S A : Set E}
    (hu : ‖u‖ = 1) {d : ℝ} (hd : 0 < d) (hd' : x-c = d • u)
    (hf : ∀ y ∈ A, gauge S (y-c) = 1) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    wallMap c u t (gauge S) '' Metric.closedBall 0 r ∈ 𝓝[A] x := by
  let a := fun y => t / ⟪u,y-c⟫
  let P := fun y => a y • (y-c) - t • u
  have he : ⟪u,x-c⟫ = d := by rw [hd',real_inner_smul_right,real_inner_self_eq_norm_sq,hu]; ring
  have h₀ : P x = 0 := by
    unfold P a
    rw [he,hd',smul_smul,div_mul_cancel₀ _ hd.ne',sub_self]
  have hi : Continuous (fun y => ⟪u,y-c⟫) := by fun_prop
  have ha : ContinuousAt a x := continuousAt_const.div hi.continuousAt (he.trans_ne hd.ne')
  have hp : ContinuousAt P x := (ha.smul (continuousAt_id.sub continuousAt_const)).sub continuousAt_const
  have hn : ∀ᶠ y in 𝓝 x, P y ∈ Metric.closedBall 0 r :=
    hp.preimage_mem_nhds (by rw [h₀]; exact Metric.closedBall_mem_nhds _ hr)
  have hpos : ∀ᶠ y in 𝓝 x, 0 < ⟪u,y-c⟫ := (hi.tendsto x).eventually (lt_mem_nhds (he.symm ▸ hd))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn,mem_nhdsWithin_of_mem_nhds hpos,
    self_mem_nhdsWithin] with y hy hy' hyA
  have hpy : P y ∈ (ℝ ∙ u)ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_right]
    unfold P a
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      hu,div_mul_cancel₀ _ (show ⟪u,y-c⟫ ≠ 0 from ne_of_gt hy')]
    ring
  let p : (ℝ ∙ u)ᗮ := ⟨P y,hpy⟩
  have he' : ray u t p = a y • (y-c) := sub_add_cancel _ _
  have hay : 0 < a y := div_pos ht hy'
  refine ⟨p,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    rw [Metric.mem_closedBall,dist_zero_right] at hy
    exact hy
  rw [wallMap,he',gauge_smul_of_nonneg hay.le,hf _ hyA,smul_eq_mul,mul_one,
    inv_smul_smul₀ hay.ne',show c + (y-c) = y by abel]

/-- A Lipschitz slice yields a relative neighborhood of every wall point
with finite surface measure. Points lacking a smooth radial representative
form a surface-null subset of that neighborhood. -/
theorem wall_patch {C : Set E} {c : E} (hc : Convex ℝ C) (hi : c ∈ interior C)
    {P : E → Prop}
    (hP : ∀ v : E, ∀ a : ℝ, 0 < a →
      DifferentiableAt ℝ (gauge ((fun y => c + y) ⁻¹' C)) v →
      c + a • v ∈ frontier (closure C) → P (c + a • v))
    {x : E} (hx : x ∈ frontier (closure C)) :
    ∃ A ∈ 𝓝[frontier (closure C)] x, surface E A < ⊤ ∧ surface E (A ∩ {y | ¬P y}) = 0 := by
  let S := (fun y => c+y) ⁻¹' C
  let f := gauge S
  obtain ⟨⟨K,hK⟩,hf⟩ := wall_data hc hi
  have hfx : f (x-c) = 1 := hf x hx
  let d := ‖x-c‖
  have hd : 0 < d := norm_pos_iff.mpr (by
    intro he
    rw [he] at hfx
    exact zero_ne_one ((show gauge S 0 = 0 from gauge_zero).symm.trans hfx))
  let u := d⁻¹ • (x-c)
  have hdu : x-c = d • u := (smul_inv_smul₀ hd.ne' _).symm
  have hu : ‖u‖ = 1 := by
    rw [show u = d⁻¹ • (x-c) by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  obtain ⟨t,ht,ht'⟩ := good_slice hu hK
  have hv : 0 < f (t • u) := by
    unfold u f
    unfold f at hfx
    rw [gauge_smul_of_nonneg ht.le,gauge_smul_of_nonneg (inv_pos.mpr hd).le,hfx]
    simp only [smul_eq_mul]
    positivity
  obtain ⟨r,hr,hr',L,hL⟩ := wall_lipschitz c u t hK hv
  let D := Metric.closedBall (0 : (ℝ ∙ u)ᗮ) r
  let N := {p : (ℝ ∙ u)ᗮ | ¬ DifferentiableAt ℝ f (ray u t p)}
  let A := wallMap c u t f '' D
  have hn : volume N = 0 := ae_iff.mp ht'
  obtain ⟨ha,hz⟩ := wall_measure hu hL (isCompact_closedBall _ _) hn
  refine ⟨A ∩ frontier (closure C),inter_mem (wall_cover hu hd hdu hf ht hr) self_mem_nhdsWithin,
    measure_lt_top_mono inter_subset_left ha,measure_mono_null ?_ hz⟩
  rintro y ⟨⟨⟨p,hp,rfl⟩,hy⟩,hno⟩
  refine ⟨p,⟨hp,?_⟩,rfl⟩
  exact fun hd => hno (hP _ _ (inv_pos.mpr (hr' p hp)) hd hy)

end BPS.Perimeter
