module

public import BPS.PerimeterBound
public import BPS.PerimeterPatch

/-! The mass growth bound with the actual weighted perimeter, for any convex domain. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Perimeter Filter
open scoped Topology

omit [CompleteSpace D] in
theorem compact_gain (h : b.PerimeterData) {L : ℝ} (hL : 1 < L) {K : Set E} (hk : IsCompact K) :
    b.cheap (frontier (closure b.S) ∩ K) (b.scale*L*b.wall (surface E)) := by
  obtain ⟨M,hm⟩ := h.lower
  have hs := b.nonempty_inside h.positive
  have := b.wall_finite h.boundary
  let W := frontier (closure b.S)
  obtain ⟨hu,hr⟩ := b.wall_real h.boundary
  have hc (x : E) (hx : x ∈ W) {q : ℝ} (hq : 1 < q) (hc : Cone b.S q x) :
      b.affordable b.wallMeasure W (b.scale*q) x := by
    obtain ⟨r,hr',h'⟩ := b.patch_gain h.epi h.positive hm hq hx hc
      (fun _ hj => surface_finite b.convex.1 hs hj)
    refine ⟨r,hr',fun T ht hT => ?_⟩
    rw [hr T ht (hT.trans inter_subset_left)]
    exact h' T ht hT
  have ha : ∀ᵐ x ∂b.wallMeasure, b.affordable b.wallMeasure W (b.scale*L) x := by
    have hh : b.wallMeasure ≪ (surface E).restrict W := withDensity_absolutelyContinuous _ _
    apply hh.ae_le
    filter_upwards [ae_restrict_mem (μ := surface E) (isClosed_frontier.measurableSet),
      cone_ae b.convex.1 hs hL] with x hx hu
    exact hc x hx hL hu
  have hc' (x) (hx : x ∈ W) : ∃ p, b.affordable b.wallMeasure W p x := by
    obtain ⟨q,hq,hq'⟩ := b.rough_cone hs hx
    exact ⟨_,hc _ hx hq hq'⟩
  have hp := mul_nonneg b.scales.1.le (zero_le_one.trans hL.le)
  have hr' := b.cheap_ae (b.finite h.epi h.positive hm) (hk.inter_left isClosed_frontier)
    inter_subset_left hp ha hc'
  rw [← hu]
  exact b.cheap_mono hr' subset_rfl (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hp)

omit [CompleteSpace D] in
theorem perimeter_growth (h : b.PerimeterData) :
    ∀ t, 0 ≤ t → (∫ x, b.A x t) ≤ (∫ x, b.A x 0) * exp (t*(b.scale*b.P)) := by
  intro t ht
  rcases ht.eq_or_lt with he|ht'
  · simp [← he]
  obtain ⟨M,hm⟩ := h.lower
  have hi := b.finite h.epi h.positive hm
  have hu := b.secant_from_wall h (fun _ hL _ hk => b.compact_gain h hL hk) ht'
  have hp := h.bound
  rw [perimeter,div_le_iff₀ (show 0 < b.mass volume 0 0 from h.positive)] at hp
  have hs : (log (∫ x, b.A x t) - log (∫ x, b.A x 0))/t ≤ b.scale * b.P := by
    apply le_of_mul_le_mul_left _ h.positive
    exact hu.trans ((mul_le_mul_of_nonneg_left hp b.scales.1.le).trans
      (le_of_eq (by unfold mass A; ring)))
  have htpos := h.positive.trans_le (integral_mono (hi 0 le_rfl) (hi t ht)
    (fun x => b.grows x (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht))
  rw [← log_le_log_iff htpos (mul_pos h.positive (exp_pos _)),
    log_mul h.positive.ne' (exp_pos _).ne',log_exp]
  linarith only [(div_le_iff₀ ht').mp hs]

theorem perimeter_geometry (h : b.PerimeterData) :
    Reading.Geometry volume b.A b.U (b.scale*b.P) := by
  obtain ⟨M,hm⟩ := h.lower
  exact ⟨⟨mul_nonneg b.scales.1.le b.hp.le,b.scales.2.1⟩,b.measurable_slice h.epi le_rfl,
    b.nonneg,b.finite h.epi h.positive hm,b.grows,h.positive,b.perimeter_growth h,
    b.measurable,b.dominates,b.witness⟩

end BPS.Blocks
