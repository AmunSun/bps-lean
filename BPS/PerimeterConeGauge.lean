module

public import BPS.PerimeterCone
public import Mathlib.Analysis.Convex.Gauge

/-! Cones induced by the differential of the Minkowski functional. -/

public section
open MeasureTheory Set Real Filter Submodule
open scoped ENNReal Topology InnerProductSpace RealInnerProductSpace
namespace BPS.Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem gauge_cone {C : Set E} {c v : E} {L a : ℝ}
    (hc : Convex ℝ C) (hi : c ∈ interior C) (hl : 1 < L) (ha : 0 < a)
    (hd : DifferentiableAt ℝ (gauge ((fun y => c + y) ⁻¹' C)) v)
    (hx : c + a • v ∈ frontier (closure C)) : Cone C L (c + a • v) := by
  let D := (Homeomorph.addLeft c) ⁻¹' C
  have hD : Convex ℝ D := by
    intro x hx y hy b d hb hd hbd
    have he : c + (b • x + d • y) = b • (c+x) + d • (c+y) := by
      rw [smul_add b,smul_add d,add_add_add_comm,← add_smul,hbd,one_smul]
    change c + (b • x + d • y) ∈ C
    rw [he]
    exact hc (show c+x ∈ C from hx) (show c+y ∈ C from hy) hb hd hbd
  have h0 : D ∈ 𝓝 (0:E) := by
    rw [← mem_interior_iff_mem_nhds]
    unfold D
    rw [← Homeomorph.preimage_interior]
    change c + 0 ∈ interior C
    simpa using hi
  have hv : gauge D (a • v) = 1 := by
    apply (gauge_eq_one_iff_mem_frontier hD h0).mpr
    unfold D
    rw [← Homeomorph.preimage_frontier]
    exact frontier_closure_subset hx
  have he : a * gauge D v = 1 := by
    rw [gauge_smul_of_nonneg ha.le,smul_eq_mul] at hv
    exact hv
  have hg : ConvexOn ℝ univ (gauge D) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ p q hp hq _
    have h := gauge_add_le hD (absorbent_nhds_zero h0) (p • x) (q • y)
    rw [gauge_smul_of_nonneg hp,gauge_smul_of_nonneg hq] at h
    exact h
  have hp : gauge D 0 < gauge D v := by
    rw [gauge_zero]
    exact pos_of_mul_pos_right (he.symm ▸ one_pos) ha.le
  obtain ⟨u,r,hu,hr,hf⟩ := smooth_cone hg hd hp hl
  refine ⟨u,a*r,hu,mul_pos ha hr,?_⟩
  intro z hz
  let w := z - (c+a • v - (a*r) • (L • u))
  let p := v-r • (L • u) + a⁻¹ • w
  have he' : c+a • p = z := by
    unfold p
    rw [smul_add,smul_inv_smul₀ ha.ne']
    unfold w
    module
  have hw : ‖a⁻¹ • w‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha]
    exact hz
  have h' : gauge D (a • p) < 1 := by
    rw [gauge_smul_of_nonneg ha.le,smul_eq_mul,← he]
    exact mul_lt_mul_of_pos_left (hf _ hw) ha
  have h'' := (gauge_lt_one_iff_mem_interior hD h0).mp h'
  unfold D at h''
  rw [← Homeomorph.preimage_interior] at h''
  rw [← he']
  exact h''

end BPS.Perimeter
