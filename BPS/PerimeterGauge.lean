module

public import BPS.PerimeterGaugeWall
public import BPS.PerimeterConeGauge

/-! Local finiteness and almost-everywhere cones on arbitrary convex walls.
This argument does not require a bounded domain or a smooth boundary. -/

public section
open MeasureTheory Set Filter Submodule
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace BPS.Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem compact_wall {C : Set E} (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    {L : ℝ} (hl : 1 < L) {K : Set E} (hk : IsCompact K) :
    surface E (frontier (closure C) ∩ K) < ⊤ ∧
      surface E ((frontier (closure C) ∩ K) ∩ {x | ¬ Cone C L x}) = 0 := by
  obtain ⟨c,hc'⟩ := hi
  let W := frontier (closure C) ∩ K
  let B := {x | ¬ Cone C L x}
  have hW : IsCompact W := hk.inter_left isClosed_frontier
  have ha (x : W) : ∃ A ∈ 𝓝[W] x.val,
      surface E A < ⊤ ∧ surface E (A ∩ B) = 0 := by
    obtain ⟨A,hA,hfin,hnull⟩ := wall_patch hc hc' (P := Cone C L)
      (fun _ _ hp hd hx => gauge_cone hc hc' hl hp hd hx) x.property.1
    exact ⟨A,nhdsWithin_mono _ inter_subset_left hA,hfin,hnull⟩
  choose A hA hfin hnull using ha
  obtain ⟨t,ht⟩ := hW.elim_nhdsWithin_subcover' (fun x hx => A ⟨x,hx⟩)
    (fun x hx => hA ⟨x,hx⟩)
  change W ⊆ ⋃ x ∈ (t : Set W), A x at ht
  refine ⟨measure_lt_top_mono ht (measure_biUnion_lt_top t.finite_toSet fun i _ => hfin i),?_⟩
  refine measure_mono_null (inter_subset_inter ht (Subset.rfl (s := B))) ?_
  simp_rw [iUnion_inter]
  exact (measure_biUnion_null_iff t.finite_toSet.countable).mpr fun i _ => hnull i

theorem surface_finite {C : Set E} (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    {K : Set E} (hk : IsCompact K) : surface E (frontier (closure C) ∩ K) ≠ ⊤ :=
  (compact_wall hc hi one_lt_two hk).1.ne

theorem cone_ae {C : Set E} {L : ℝ} (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    (hl : 1 < L) : ∀ᵐ x ∂(surface E).restrict (frontier (closure C)), Cone C L x := by
  let N := fun n : ℕ => (frontier (closure C) ∩ Metric.closedBall (0:E) (n:ℝ)) ∩
    {x | ¬ Cone C L x}
  have hn (n : ℕ) : surface E (N n) = 0 :=
    (compact_wall hc hi hl (isCompact_closedBall _ _)).2
  rw [ae_restrict_iff' isClosed_frontier.measurableSet,ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null hn)
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  obtain ⟨hw,hnc⟩ := not_imp.mp hx
  exact mem_iUnion.mpr ⟨n,⟨hw,by simpa [Metric.mem_closedBall] using hn.le⟩,hnc⟩

end BPS.Perimeter
