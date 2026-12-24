module

public import BPS.PerimeterCone

/-! Crossing a convex wall along one prescribed direction. -/

public section
open Set Filter
open scoped Topology
namespace BPS.Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cross_segment {C : Set E} {x u : E} {d : ℝ} (hd : 0 < d)
    (hin : x - d • u ∈ interior C) (hout : x - (-d) • u ∉ closure C) :
    ∃ a : ℝ, |a| ≤ d ∧ x - a • u ∈ frontier (closure C) := by
  let F := fun a : ℝ => x - a • u
  have hF : Continuous F := by unfold F; fun_prop
  by_contra! hn
  let A := F ⁻¹' interior (closure C)
  let B := F ⁻¹' (closure C)ᶜ
  have hA : IsOpen A := isOpen_interior.preimage hF
  have hB : IsOpen B := isClosed_closure.isOpen_compl.preimage hF
  have hs : Icc (-d) d ⊆ A ∪ B := by
    intro a ha
    by_cases h : F a ∈ closure C
    · exact Or.inl (by
        by_contra h'
        exact hn a (abs_le.mpr ha) ⟨subset_closure h,h'⟩)
    exact Or.inr h
  have hle : -d ≤ d := by linarith
  obtain ⟨a,_,ha,hb⟩ := isPreconnected_Icc A B hA hB hs
    ⟨d,right_mem_Icc.mpr hle,interior_mono subset_closure hin⟩
    ⟨-d,left_mem_Icc.mpr hle,hout⟩
  exact hb (interior_subset ha)

theorem cross {C : Set E} {u : E} {K : Set E} (hc : Convex ℝ C) (_hu : ‖u‖ = 1)
    (_hk : IsCompact K) (hK : K ⊆ frontier (closure C))
    (hd : ∀ z ∈ K, ∃ d : ℝ, 0 < d ∧ z - d • u ∈ interior C)
    {ε : ℝ} (hε : 0 < ε) : ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, ∃ a : ℝ, |a| < ε ∧ x - a • u ∈ frontier (closure C) := by
  let A := {x : E | ∃ a : ℝ, |a| < ε ∧ x - a • u ∈ frontier (closure C)}
  refine ⟨interior A,isOpen_interior,?_,fun _ h => interior_subset h⟩
  intro z hz
  obtain ⟨d,hd',hi⟩ := hd z hz
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hd' hε)
  have ht : 0 < r / d := div_pos hr hd'
  have ht' : 0 < 1 - r/d := sub_pos.mpr ((div_lt_one hd').mpr (lt_min_iff.mp hr').1)
  have hw : z ∈ frontier C := frontier_closure_subset (hK hz)
  have hin : z - r • u ∈ interior C := by
    apply hc.openSegment_interior_closure_subset_interior hi hw.1
    refine ⟨r/d,1-r/d,ht,ht',by ring,?_⟩
    rw [smul_sub,smul_smul,div_mul_cancel₀ _ hd'.ne']
    module
  have hout : z - (-r) • u ∉ closure C := by
    intro h
    apply hw.2
    apply hc.openSegment_interior_closure_subset_interior hin h
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    module
  have h₁ : ∀ᶠ x in 𝓝 z, x - r • u ∈ interior C :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hin)
  have h₂ : ∀ᶠ x in 𝓝 z, x - (-r) • u ∉ closure C :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hout)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h₁,h₂] with x hx h'x
  obtain ⟨a,ha,hw'⟩ := cross_segment hr hx h'x
  exact ⟨a,lt_of_le_of_lt ha (lt_min_iff.mp hr').2,hw'⟩

end BPS.Perimeter
