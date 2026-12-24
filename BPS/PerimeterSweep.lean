module

public import BPS.PerimeterProjection

/-!
Directional sweeps of a hard wall. Sections are measured by projection,
without assuming that their images are measurable or selecting a measurable
representative of the point where a ray meets the wall.
-/

public section
open MeasureTheory Set Real Filter Submodule
open scoped ENNReal Topology InnerProductSpace

namespace BPS.Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem lines {u : E} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun p : ℝ × (ℝ ∙ u)ᗮ => (p.2 : E) + p.1 • u) volume volume := by
  let K := ℝ ∙ u
  let e : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton u hu
  have h1 := e.measurePreserving.prod (MeasurePreserving.id (volume : Measure Kᗮ))
  have h2 := WithLp.volume_preserving_toLp K Kᗮ
  have h3 := K.orthogonalDecomposition.symm.measurePreserving
  have h := h3.comp (h2.comp h1)
  have he : K.orthogonalDecomposition.symm ∘ WithLp.toLp 2 ∘ Prod.map e id =
      (fun p : ℝ × Kᗮ => (p.2 : E) + p.1 • u) := by
    funext p
    change p.1 • u + (p.2 : E) = _
    exact add_comm _ _
  rw [he] at h
  exact h

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem chord {C : Set E} (hc : Convex ℝ C) {x u : E} {p q t : ℝ}
    (ht : 0 ≤ t) (hp : x + p • u ∉ C)
    (hp' : x + p • u - t • u ∈ C) (hq' : x + q • u - t • u ∈ C) :
    q - p ≤ t := by
  by_contra! h
  have hq : 0 < q-p := by linarith
  let a := t / (q-p)
  have ha : 0 ≤ a := div_nonneg ht hq.le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hq).mpr h.le)
  have he : (1-a) • (x+p • u - t • u) + a • (x+q • u - t • u) = x+p • u := by
    have he' : a * (q-p) = t := div_mul_cancel₀ _ hq.ne'
    calc
      _ = x+p • u + (a * (q-p)-t) • u := by module
      _ = _ := by rw [he',sub_self,zero_smul,add_zero]
  exact hp (he ▸ hc hp' hq' hb ha (by ring : 1-a+a = 1))

theorem sweep {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    {C A W : Set E} (hc : Convex ℝ C) (ha : MeasurableSet A)
    (hstrip : ∀ x ∈ A, x ∉ C ∧ x - t • u ∈ C)
    (hwall : ∀ x ∈ A, ∃ a : ℝ, x - a • u ∈ W) :
    volume A ≤ ENNReal.ofReal t * surface E W := by
  let K := (ℝ ∙ u)ᗮ
  let P := K.orthogonalProjectionOnto
  let F := fun p : ℝ × K => (p.2 : E) + p.1 • u
  have hm : MeasurePreserving F := lines hu
  have h0 : u ≠ 0 := by intro h; simp [h] at hu
  have hK : Module.finrank ℝ K = Module.finrank ℝ E - 1 := by
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton h0] at h
    unfold K
    omega
  have hP : P u = 0 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (by
    unfold K
    rw [Submodule.orthogonal_orthogonal]
    exact Submodule.mem_span_singleton_self u)
  let B := toMeasurable volume (P '' W)
  have hb : MeasurableSet B := measurableSet_toMeasurable _ _
  have hp : volume B ≤ surface E W := by
    unfold B
    rw [measure_toMeasurable]
    exact projection K hK W
  rw [← hm.measure_preimage ha.nullMeasurableSet]
  change (volume.prod volume) (F ⁻¹' A) ≤ _
  rw [Measure.prod_apply_symm (ha.preimage hm.measurable)]
  refine le_trans (b := ∫⁻ y, B.indicator (fun _ => ENNReal.ofReal t) y)
    (lintegral_mono fun y => ?_) ?_
  · let S := (fun a : ℝ => (y:E) + a • u) ⁻¹' A
    change volume S ≤ _
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
      intro p hp q hq
      have hp' := hstrip ((y:E) + p • u) hp
      have hq' := hstrip ((y:E) + q • u) hq
      rw [edist_dist,Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr
        ⟨chord hc ht hq'.1 hq'.2 hp'.2,chord hc ht hp'.1 hp'.2 hq'.2⟩)
    rw [indicator_of_notMem hy]
    suffices S = ∅ by simp [this]
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨a,ha'⟩ := hwall ((y:E) + p • u) hp
    apply hy
    apply subset_toMeasurable volume (P '' W)
    refine ⟨_,ha',?_⟩
    rw [map_sub,map_add,map_smul,map_smul,hP,smul_zero,smul_zero,sub_zero,add_zero]
    exact K.orthogonalProjectionOnto_mem_subspace_eq_self _
  rw [lintegral_indicator_const hb]
  exact mul_le_mul_of_nonneg_left hp bot_le

/-- Weighted form of the directional exterior sweep bound. The wall
point may depend nonmeasurably on x. Only f and g are integrated. -/
theorem weighted_sweep {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    {C A W : Set E} (hc : Convex ℝ C) (ha : MeasurableSet A)
    (hstrip : ∀ x ∈ A, x ∉ C ∧ x - t • u ∈ C)
    {f g : E → ℝ} (hf : Measurable f) (if' : IntegrableOn f A)
    (ig : IntegrableOn g W (surface E)) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x)
    (hwall : ∀ x ∈ A, ∃ a : ℝ, x - a • u ∈ W ∧ f x ≤ g (x - a • u)) :
    (∫ x in A, f x) ≤ t * ∫ x in W, g x ∂surface E := by
  have nnf : 0 ≤ᵐ[volume.restrict A] f := ae_of_all _ nf
  have nng : 0 ≤ᵐ[(surface E).restrict W] g := ae_of_all _ ng
  have hn : 0 ≤ t * ∫ x in W, g x ∂surface E :=
    mul_nonneg ht (integral_nonneg ng)
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rw [ENNReal.ofReal_mul ht,ofReal_integral_eq_lintegral_ofReal if' nnf,
    ofReal_integral_eq_lintegral_ofReal ig nng,
    lintegral_eq_lintegral_meas_lt _ nnf if'.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ nng ig.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro s
  have hfs : MeasurableSet {x | s < f x} := measurableSet_lt measurable_const hf
  dsimp only
  rw [Measure.restrict_apply hfs]
  refine (sweep (W := {x | s < g x} ∩ W) hu ht hc (hfs.inter ha)
    (fun x hx => hstrip x hx.2) ?_).trans
    (mul_le_mul_of_nonneg_left (Measure.le_restrict_apply _ _) bot_le)
  intro x hx
  obtain ⟨a,hw,he⟩ := hwall x hx.2
  exact ⟨a,lt_of_lt_of_le hx.1 he,hw⟩

end BPS.Perimeter
