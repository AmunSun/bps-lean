module

public import BPS.PerimeterFull

/-! Localize a compact set by balls whose boundaries have zero mass.
Each step closes the part in one ball but removes only its interior,
leaving a compact remainder and an overlap of measure zero. -/

public section
open MeasureTheory Set Metric
namespace BPS.Perimeter

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- At most countably many concentric spheres can carry positive mass. -/
theorem null_radius (μ : Measure E) [IsFiniteMeasure μ] (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ Ioo 0 r, μ (sphere x t) = 0 := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := sphere x)
    (fun _ => isClosed_sphere.measurableSet) (by
      intro s t hst
      exact disjoint_left.mpr fun _ hs ht =>
        hst ((mem_sphere.mp hs).symm.trans (mem_sphere.mp ht)))
  have he := measure_sdiff_null (s := Ioo 0 r) (h.measure_zero volume)
  have hp : 0 < ENNReal.ofReal (r - 0) := by simpa using hr
  rw [← Real.volume_Ioo,← he] at hp
  simpa [Set.Nonempty] using nonempty_of_measure_ne_zero hp.ne'

/-- A property on compact pieces that is additive across null overlaps
is global if it holds on every sufficiently small compact subset. -/
theorem cover (μ : Measure E) [IsFiniteMeasure μ] {K : Set E} (hk : IsCompact K)
    (P : Set E → Prop) (h0 : P ∅)
    (hu : ∀ A B, IsCompact A → IsCompact B → P A → P B → μ (A ∩ B) = 0 → P (A ∪ B))
    (hl : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ S : Set E, IsCompact S →
      S ⊆ K ∩ ball x r → P S) : P K := by
  classical
  have hball (x : K) : ∃ r : ℝ, 0 < r ∧ μ (sphere x.val r) = 0 ∧
      ∀ S : Set E, IsCompact S → S ⊆ K ∩ closedBall x.val r → P S := by
    obtain ⟨r,hr,hp⟩ := hl x x.property
    obtain ⟨s,⟨hs,hsr⟩,hμ⟩ := null_radius μ x.val hr
    exact ⟨s,hs,hμ,fun S hc ht => hp S hc
      (ht.trans (inter_subset_inter_right _ (closedBall_subset_ball hsr)))⟩
  choose r hr hμ hp using hball
  let U := fun x : K => ball x.val (r x)
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩)
  suffices h : ∀ s : Finset K, ∀ A : Set E, IsCompact A → A ⊆ K →
      A ⊆ ⋃ x ∈ s, U x → P A from h t K hk (Subset.refl _) ht
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A _ _ ha
    simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty,subset_empty_iff] at ha
    exact ha.symm ▸ h0
  | @insert x s _ ih =>
    intro A hc ha hcvr
    let B := A ∩ closedBall x.val (r x)
    let C := A \ U x
    have hb : IsCompact B := hc.inter_right isClosed_closedBall
    have hd : IsCompact C := hc.diff isOpen_ball
    have hb' := hp x B hb (inter_subset_inter_left _ ha)
    have hd' : P C := by
      apply ih C hd (sdiff_subset.trans ha)
      intro y hy
      obtain ⟨i,hi,hy'⟩ := mem_iUnion₂.mp (hcvr hy.1)
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact (hy.2 hy').elim
      exact mem_iUnion₂.mpr ⟨i,hi,hy'⟩
    have hnull : μ (B ∩ C) = 0 := by
      apply measure_mono_null _ (hμ x)
      intro y hy
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hy.1.2) (not_lt.mp hy.2.2))
    have he : B ∪ C = A := by
      refine Subset.antisymm (union_subset inter_subset_left sdiff_subset) ?_
      intro y hy
      by_cases h : y ∈ U x
      · exact Or.inl ⟨hy,ball_subset_closedBall h⟩
      exact Or.inr ⟨hy,h⟩
    exact he ▸ hu B C hb hd hb' hd' hnull

end BPS.Perimeter
