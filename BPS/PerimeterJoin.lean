module

public import BPS.PerimeterCover

/-! Local mass estimates with a finite budget on the boundary. -/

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

/-- A neighborhood estimate, phrased with an additive slack so the
neighborhood may shrink as the required accuracy increases. -/
@[expose] def cheap (K : Set E) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ x in U, b.A x t) - (∫ x in U, b.A x 0) ≤ t*(p+ε)

omit [CompleteSpace D] in
theorem cheap_mono {K H : Set E} {p q : ℝ} (h : b.cheap K p) (hs : H ⊆ K) (hp : p ≤ q) :
    b.cheap H q := by
  intro ε hε
  obtain ⟨U,ho,hK,hu⟩ := h ε hε
  refine ⟨U,ho,hs.trans hK,?_⟩
  filter_upwards [self_mem_nhdsWithin,hu] with t ht hx
  exact hx.trans (mul_le_mul_of_nonneg_left (by gcongr) (le_of_lt ht))

omit [CompleteSpace D] in
theorem union_gain (hi : ∀ t, 0 ≤ t → Integrable (fun x => b.A x t))
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) {t : ℝ} (ht : 0 < t) :
    (∫ x in U ∪ V, b.A x t) - (∫ x in U ∪ V, b.A x 0) ≤
      ((∫ x in U, b.A x t) - (∫ x in U, b.A x 0)) +
      ((∫ x in V, b.A x t) - ∫ x in V, b.A x 0) := by
  have h0 := hi 0 le_rfl
  have ht' := hi t (le_of_lt ht)
  let f := fun x => b.A x t - b.A x 0
  have hf : Integrable f := ht'.sub h0
  let F := fun A : Set E => A.indicator f
  have he (A : Set E) (hm : MeasurableSet A) : (∫ x, F A x) =
      (∫ x in A, b.A x t) - ∫ x in A, b.A x 0 := by
    unfold F f
    rw [integral_indicator hm,integral_sub ht'.integrableOn h0.integrableOn]
  have he' : (∫ x, F (U ∪ V) x) ≤ ∫ x, F U x + F V x := by
    apply integral_mono (hf.indicator (hU.union hV).measurableSet)
      ((hf.indicator hU.measurableSet).add (hf.indicator hV.measurableSet))
    intro x
    have hx : 0 ≤ f x := sub_nonneg.mpr (b.grows x le_rfl (le_of_lt ht) (le_of_lt ht))
    by_cases hux : x ∈ U <;> by_cases hvx : x ∈ V <;> simp [hux,hvx,hx]
  rw [integral_add (hf.indicator hU.measurableSet) (hf.indicator hV.measurableSet),
    he _ hU.measurableSet,he _ hV.measurableSet,he _ (hU.union hV).measurableSet] at he'
  exact he'

omit [CompleteSpace D] in
theorem cheap_union (hi : ∀ t, 0 ≤ t → Integrable (fun x => b.A x t))
    {K H : Set E} {p q : ℝ} (h : b.cheap K p) (h' : b.cheap H q) :
    b.cheap (K ∪ H) (p+q) := by
  intro ε hε
  obtain ⟨U,hU,hu,h₁⟩ := h _ (half_pos hε)
  obtain ⟨V,hV,hv,h₂⟩ := h' _ (half_pos hε)
  refine ⟨U ∪ V,hU.union hV,union_subset_union hu hv,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,h₂] with t ht ha hb
  have he' := b.union_gain hi hU hV ht
  linarith only [he',ha,hb]

@[expose] def affordable (μ : Measure E) (W : Set E) (p : ℝ) (x : E) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ K : Set E, IsCompact K → K ⊆ W ∩ Metric.ball x r →
    b.cheap K (p*μ.real K)

omit [CompleteSpace D] in
theorem affordable_open (μ : Measure E) (W : Set E) (p : ℝ) :
    IsOpen {x | b.affordable μ W p x} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨r,hr,h⟩
  refine ⟨r/2,half_pos hr,?_⟩
  intro y hy
  refine ⟨r/2,half_pos hr,fun K hk hs => h K hk ?_⟩
  intro z hz
  exact ⟨(hs hz).1,Metric.mem_ball.mpr (by
    linarith [dist_triangle z y x,Metric.mem_ball.mp hy,Metric.mem_ball.mp (hs hz).2])⟩

omit [CompleteSpace D] in
theorem cheap_cover (hi : ∀ t, 0 ≤ t → Integrable (fun x => b.A x t))
    {μ : Measure E} [IsFiniteMeasure μ] {W K : Set E} {p : ℝ}
    (hk : IsCompact K) (hw : K ⊆ W)
    (h : ∀ x ∈ K, b.affordable μ W p x) : b.cheap K (p*μ.real K) := by
  apply Perimeter.cover μ hk (fun S => b.cheap S (p*μ.real S))
  · intro ε hε
    refine ⟨∅,isOpen_empty,subset_rfl,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using mul_nonneg (le_of_lt ht) hε.le
  · intro A B _ hb ha' hb' hm
    rw [measureReal_def,measure_union₀ hb.measurableSet.nullMeasurableSet hm,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),mul_add]
    exact b.cheap_union hi ha' hb'
  intro x hx
  obtain ⟨r,hr,h⟩ := h x hx
  exact ⟨r,hr,fun S hs ht => h S hs (ht.trans (inter_subset_inter hw subset_rfl))⟩

omit [CompleteSpace D] in
theorem cheap_ae (hi : ∀ t, 0 ≤ t → Integrable (fun x => b.A x t))
    {μ : Measure E} [IsFiniteMeasure μ] {W K : Set E} (hk : IsCompact K) (hw : K ⊆ W)
    {p : ℝ} (hp : 0 ≤ p) (ha : ∀ᵐ x ∂μ, b.affordable μ W p x)
    (hr : ∀ x ∈ W, ∃ q, b.affordable μ W q x) :
    b.cheap K (p*μ.real K) := by
  let G := {x | b.affordable μ W p x}
  let F := K \ G
  have hf : IsCompact F := hk.diff (b.affordable_open μ W p)
  have hz : μ F = 0 := measure_mono_null (show F ⊆ Gᶜ from fun _ h => h.2) (ae_iff.mp ha)
  have hc : b.cheap F (p*μ.real F) := by
    apply b.cheap_cover hi hf (Subset.refl F)
    intro x hx
    obtain ⟨q,r,h₀,h⟩ := hr x (hw hx.1)
    refine ⟨r,h₀,fun S hs hS => ?_⟩
    have h' := h S hs (hS.trans (inter_subset_inter (sdiff_subset.trans hw) subset_rfl))
    have hz' := measure_mono_null (hS.trans inter_subset_left) hz
    simpa only [measureReal_def,hz',ENNReal.toReal_zero,mul_zero] using h'
  rw [measureReal_def,hz,ENNReal.toReal_zero,mul_zero] at hc
  intro ε hε
  obtain ⟨U,hU,hu,hu'⟩ := hc _ (half_pos hε)
  have hg : b.cheap (K \ U) (p*μ.real (K \ U)) := by
    apply b.cheap_cover hi (hk.diff hU) (sdiff_subset.trans hw)
    intro x hx
    exact show x ∈ G from by_contra fun h => hx.2 (hu ⟨hx.1,h⟩)
  obtain ⟨V,hV,hv,hv'⟩ := hg _ (half_pos hε)
  have hh : K ⊆ U ∪ V := fun x hx => or_iff_not_imp_left.mpr fun h => hv ⟨hx,h⟩
  refine ⟨U ∪ V,hU.union hV,hh,?_⟩
  filter_upwards [self_mem_nhdsWithin,hu',hv'] with t ht ha' hb'
  have hh' := b.union_gain hi hU hV ht
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := μ) (show K \ U ⊆ K from sdiff_subset)) hp) (le_of_lt ht)
  linarith only [hh',ha',hb',hm]

end BPS.Blocks
