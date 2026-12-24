module

public import BPS.PerimeterFull

/-! On a compact set away from the boundary, exterior points cannot
be reached at small scales. At interior points, convexity only needs
a gradient bound at the starting point, not at the minimizing witness. -/

public section
open MeasureTheory Set Real Filter Metric
open scoped RealInnerProductSpace Topology NNReal

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

omit [MeasurableSpace E] [BorelSpace E] in
theorem slope_point {x : E} {t L : ℝ} (hs : x ∈ b.S) (hd : DifferentiableAt ℝ b.h x)
    (hL : ‖gradient b.h x‖ ≤ L) (ht : 0 ≤ t) :
    b.A x t ≤ b.A x 0 + b.scale*t * exp (L*b.scale*t) * b.slopeDensity x := by
  have hs0 := b.nonneg x 0 le_rfl
  have ht0 := mul_nonneg b.scales.1.le ht
  apply csSup_le (show (b.levels 0 x t).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl|⟨z,hz,w,_,hc,rfl⟩)
  · unfold slopeDensity
    positivity
  have hdist : ‖x-z‖ ≤ b.scale*t :=
    le_of_sq_le_sq (by linarith [sq_nonneg w]) ht0
  have hgrad : b.h x - b.h z ≤ ‖gradient b.h x‖ * (b.scale*t) :=
    (Perimeter.support b.convex hs hz hd).trans
      (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  have hloc : b.h x - b.h z ≤ L*b.scale*t := by
    rw [mul_assoc]
    exact hgrad.trans (mul_le_mul_of_nonneg_right hL ht0)
  have h := Perimeter.exp_diff_bound hgrad hloc (mul_nonneg (norm_nonneg _) ht0)
  have he : b.raw x z = exp (b.h x-b.h z) * b.A x 0 := by
    rw [target,ite_eq_left hs,raw,raw,← exp_add]
    congr 1
    ring
  rw [zero_mul,exp_zero,one_mul,he,slopeDensity]
  exact (mul_le_mul_of_nonneg_right h hs0).trans (le_of_eq (by ring))

/-- Interior first variation on any compact set, including compact sets
with components on both sides of the constraint. -/
theorem away {K : Set E} (hk : IsCompact K) (hi : (interior b.S).Nonempty)
    (hd : Disjoint K (frontier (closure b.S))) :
    ∃ L : ℝ, ∀ᶠ t in 𝓝[>] 0, ∀ᵐ x, x ∈ K →
      b.A x t ≤ b.A x 0 + b.scale*t * exp (L*b.scale*t) * b.slopeDensity x := by
  have hin : K ∩ closure b.S ⊆ interior b.S := by
    rw [← b.convex.1.interior_closure_eq_interior_of_nonempty_interior hi]
    intro x hx
    by_contra h
    exact disjoint_left.mp hd hx.1 ⟨subset_closure hx.2,h⟩
  have hout : K \ interior b.S ⊆ (closure b.S)ᶜ :=
    fun _ hx h => hx.2 (hin ⟨hx.1,h⟩)
  obtain ⟨δ,hδ,hout'⟩ := (hk.diff isOpen_interior).exists_thickening_subset_open
    isClosed_closure.isOpen_compl hout
  have hc := hk.inter_right (isClosed_closure (s := b.S))
  obtain ⟨r,hr,hr'⟩ := hc.exists_cthickening_subset_open isOpen_interior hin
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hc.cthickening (r := r)) (b.convex.locallyLipschitzOn_interior.mono hr')
  have hl := hL.mono (thickening_subset_cthickening _ _)
  refine ⟨L,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ b.scales.1)] with t ht
  have htδ : b.scale*t < δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ b.scales.1).mp ht.2
  filter_upwards [hl.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx hxK
  by_cases hs : x ∈ interior b.S
  · have hx' := self_subset_thickening hr (K ∩ closure b.S)
      (show x ∈ K ∩ closure b.S from ⟨hxK,subset_closure (interior_subset hs)⟩)
    have hn := isOpen_thickening.mem_nhds hx'
    refine b.slope_point (interior_subset hs) ((hx hx').differentiableAt hn) ?_ ht.1.le
    simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ hn hl
  have ht0 := mul_nonneg b.scales.1.le ht.1.le
  have hs0 := b.nonneg x 0 le_rfl
  apply csSup_le (show (b.levels 0 x t).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl|⟨z,hz,w,_,hc',rfl⟩)
  · unfold slopeDensity
    positivity
  have hdist : ‖x-z‖ ≤ b.scale*t :=
    le_of_sq_le_sq (by linarith [sq_nonneg w]) ht0
  have hnear : z ∈ thickening δ (K \ interior b.S) := by
    refine mem_thickening_iff.mpr ⟨x,⟨hxK,hs⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    exact hdist.trans_lt htδ
  exact (hout' hnear (subset_closure hz)).elim

end BPS.Blocks
