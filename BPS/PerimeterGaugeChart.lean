module

public import BPS.PerimeterSweep
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Calculus.Rademacher

/-! Positive transverse slices and the radial gauge chart.

An affine slice is chosen by Fubini, not fixed in advance: the ambient
exceptional set of Rademacher's theorem need not be null on a fixed slice. -/

public section
open MeasureTheory Set Filter Submodule
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace BPS.Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

@[expose] noncomputable def ray (u : E) (t : ℝ) (p : (ℝ ∙ u)ᗮ) := (p:E) + t • u

@[expose] noncomputable def wallMap (c u : E) (t : ℝ) (f : E → ℝ) (p : (ℝ ∙ u)ᗮ) :=
  c + (f (ray u t p))⁻¹ • ray u t p

theorem good_slice {u : E} (hu : ‖u‖ = 1) {f : E → ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ t : ℝ, 0 < t ∧ ∀ᵐ p : (ℝ ∙ u)ᗮ, DifferentiableAt ℝ f (ray u t p) := by
  have h : ∀ᵐ z : ℝ × (ℝ ∙ u)ᗮ ∂(volume.prod volume),
      DifferentiableAt ℝ f (ray u z.1 z.2) :=
    (lines hu).quasiMeasurePreserving.ae (hf.ae_differentiableAt (μ := volume))
  have hm : volume (Ioi (0:ℝ)) ≠ 0 :=
    (isOpen_Ioi.measure_pos _ nonempty_Ioi).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ray_iso (u : E) (t : ℝ) : Isometry (ray u t) := by
  apply Isometry.of_dist_eq
  intro p q
  rw [ray,ray,dist_add_right]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem wall_lipschitz (c u : E) (t : ℝ) {f : E → ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) (hp : 0 < f (t • u)) :
    ∃ r : ℝ, 0 < r ∧ (∀ p ∈ Metric.closedBall (0 : (ℝ ∙ u)ᗮ) r, 0 < f (ray u t p)) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (wallMap c u t f) (Metric.closedBall 0 r) := by
  let δ := f (t • u) / 2
  have hδ : 0 < δ := half_pos hp
  let A := ray u t
  let w := fun p => f (A p)
  have ha : Continuous A := (ray_iso u t).continuous
  have hw : Continuous w := hf.continuous.comp ha
  have h0 : δ < w 0 := by simpa [δ,w,A,ray] using half_lt_self hp
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hw.tendsto 0).eventually (lt_mem_nhds h0))
  let S := Metric.closedBall (0 : (ℝ ∙ u)ᗮ) r
  let G := fun p => (w p)⁻¹ • A p
  have hpos (p) (h : p ∈ S) : 0 < w p := hδ.trans (hr' h)
  have hG : ContinuousOn G S :=
    (hw.continuousOn.inv₀ (fun p h => (hpos p h).ne')).smul ha.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hG
  have he (p) (h : p ∈ S) : w p • G p = A p := smul_inv_smul₀ (hpos p h).ne' _
  refine ⟨r,hr,hpos,⟨(1+K*|B|)/δ,by positivity⟩,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro p hp' q hq
  change dist (c + G p) (c + G q) ≤ (1 + K * |B|) / δ * dist p q
  rw [dist_add_left,div_mul_eq_mul_div,le_div_iff₀ hδ,mul_comm _ δ]
  have hm : |w q - w p| ≤ K * dist p q := by
    have h := hf.dist_le_mul (A q) (A p)
    rw [Real.dist_eq,show dist (A q) (A p) = dist q p from (ray_iso u t).dist_eq _ _,
      dist_comm] at h
    exact h
  calc
    _ ≤ w p * dist (G p) (G q) := mul_le_mul_of_nonneg_right (hr' hp').le dist_nonneg
    _ = dist (w p • G p) (w p • G q) := by
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (hpos p hp')]
    _ ≤ dist (w p • G p) (w q • G q) + dist (w q • G q) (w p • G q) := dist_triangle _ _ _
    _ = dist p q + |w q - w p| * ‖G q‖ := by
      rw [he p hp',he q hq,show dist (A p) (A q) = dist p q from (ray_iso u t).dist_eq _ _,
        ← he q hq,dist_eq_norm (w q • G q),← sub_smul,norm_smul,Real.norm_eq_abs]
    _ ≤ dist p q + K * dist p q * |B| :=
      add_le_add (le_refl _) (mul_le_mul hm ((hB q hq).trans (le_abs_self B)) (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem wall_measure {u c : E} (hu : ‖u‖ = 1) {f : E → ℝ} {t : ℝ}
    {L : ℝ≥0} {S : Set (ℝ ∙ u)ᗮ} (hl : LipschitzOnWith L (wallMap c u t f) S)
    (hk : IsCompact S) {N : Set (ℝ ∙ u)ᗮ} (hn : volume N = 0) :
    surface E (wallMap c u t f '' S) < ⊤ ∧ surface E (wallMap c u t f '' (S ∩ N)) = 0 := by
  let H := (ℝ ∙ u)ᗮ
  have h0 : u ≠ 0 := by intro h; simp [h] at hu
  have hH : Module.finrank ℝ H = Module.finrank ℝ E - 1 := by
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton h0] at h
    unfold H
    omega
  let k := Module.finrank ℝ H
  let m := (Measure.hausdorffMeasure (k:ℝ) : Measure H)
  have hm : m ≪ volume := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hs : m S < ⊤ := hk.measure_lt_top
  have hz : m (S ∩ N) = 0 := measure_mono_null inter_subset_right (hm hn)
  unfold surface
  dsimp only
  rw [← hH,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  have hd : 0 ≤ (k:ℝ) := by positivity
  constructor
  · refine ENNReal.mul_lt_top (diameterUnit_finite _).lt_top ?_
    exact lt_of_le_of_lt (hl.hausdorffMeasure_image_le hd)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top) hs)
  have h := (hl.mono (show S ∩ N ⊆ S from inter_subset_left)).hausdorffMeasure_image_le hd
  change _ ≤ _ * m (S ∩ N) at h
  rw [hz,mul_zero] at h
  rw [le_antisymm h bot_le,mul_zero]

end BPS.Perimeter
