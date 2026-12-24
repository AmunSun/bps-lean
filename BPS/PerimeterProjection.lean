module

public import BPS.PrekopaProduct
public import BPS.Surface

/-!
The diameter normalization in (2.1) and orthogonal projections.
The Euclidean isodiametric inequality follows by applying Prékopa–Leindler
to a compact set and its reflection. No rectifiability hypothesis is needed.
-/

public section
open MeasureTheory Set Filter Real
open scoped Pointwise ENNReal Topology
namespace BPS.Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem indicator {K : Set E} (h : IsCompact K) :
    PL.Bounded (K.indicator fun _ => (1 : ℝ)) := by
  refine ⟨measurable_const.indicator h.measurableSet,fun x => ?_,⟨1,?_⟩,?_⟩
  · by_cases hx : x ∈ K <;> simp [hx]
  · rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ K <;> simp [hx]
  apply HasCompactSupport.of_support_subset_isCompact h
  intro x hx
  by_contra he
  exact hx (indicator_of_notMem he _)

theorem isodiametric_compact {K : Set E} (h : IsCompact K) :
    volume K ≤ volume (Metric.closedBall (0:E) (Metric.diam K / 2)) := by
  by_cases hzero : volume K = 0
  · exact hzero.le.trans bot_le
  let C := Metric.closedBall (0:E) (Metric.diam K / 2)
  have hc : IsCompact C := isCompact_closedBall _ _
  have hi (S : Set E) (hs : IsCompact S) :
      (∫ x, S.indicator (fun _ => (1 : ℝ)) x) = (volume S).toReal := by
    rw [integral_indicator hs.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  have hp := ENNReal.toReal_pos hzero (h.measure_lt_top (μ := volume)).ne
  have he : volume (-K) = volume K := by
    have : (-1 : ℝ) • K = -K := by
      ext x
      simp
    rw [← this,Measure.addHaar_smul,abs_pow]
    simp
  have hm := PL.bounded (μ := (volume : Measure E)) _ _ _ (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (indicator h) (indicator h.neg) (indicator hc)
    (by rw [hi K h]; exact hp) (by rw [hi _ h.neg,he]; exact hp) (by
      intro x y hx hy
      have hx' : x ∈ K := by
        by_contra hn
        simp [hn] at hx
      have hy' : y ∈ -K := by
        by_contra hn
        rw [indicator_of_notMem hn] at hy
        exact lt_irrefl _ hy
      have hxy : (1/2:ℝ) • x + (1/2:ℝ) • y ∈ C := by
        have hd := Metric.dist_le_diam_of_mem h.isBounded hx' (show -y ∈ K from hy')
        rw [dist_eq_norm,sub_neg_eq_add] at hd
        rw [Metric.mem_closedBall,dist_zero_right,← smul_add,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
        linarith
      rw [indicator_of_mem hx',indicator_of_mem hy',indicator_of_mem hxy]
      simp)
  rw [hi _ h,hi _ h.neg,he,hi _ hc,show 1 / 2 * log (volume K).toReal +
    1 / 2 * log (volume K).toReal = log (volume K).toReal by ring,exp_log hp] at hm
  exact (ENNReal.toReal_le_toReal (h.measure_lt_top (μ := volume)).ne
    (hc.measure_lt_top (μ := volume)).ne).mp hm

theorem half_volume :
    volume (Metric.ball (0:E) (1/2)) = diameterUnit (Module.finrank ℝ E) := by
  let L := (stdOrthonormalBasis ℝ E).repr
  have hm : MeasurableSet (Metric.ball (L 0) (1/2)) := measurableSet_ball
  have h := L.measurePreserving.measure_preimage hm.nullMeasurableSet
  rw [map_zero,L.preimage_ball,map_zero] at h
  exact h

theorem isodiametric {s : Set E} (hs : Bornology.IsBounded s) :
    volume s ≤ diameterUnit (Module.finrank ℝ E) * Metric.ediam s ^ Module.finrank ℝ E := by
  refine (measure_mono subset_closure).trans ((isodiametric_compact hs.isCompact_closure).trans ?_)
  rw [Metric.diam_closure,Measure.addHaar_closedBall _ _ (div_nonneg Metric.diam_nonneg (by norm_num : (0:ℝ) ≤ 2)),
    ← half_volume (E := E),Measure.addHaar_ball_of_pos _ _ (by norm_num : (0:ℝ) < 1 / 2),
    div_eq_mul_one_div (Metric.diam s),mul_pow, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow Metric.diam_nonneg,Metric.diam,ENNReal.ofReal_toReal hs.ediam_ne_top]
  exact le_of_eq (by ring)

theorem volume_le_hausdorff :
    (volume : Measure E) ≤ diameterUnit (Module.finrank ℝ E) •
      Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) := by
  let n := Module.finrank ℝ E
  have h : (diameterUnit n)⁻¹ • (volume : Measure E) ≤ Measure.hausdorffMeasure (n:ℝ) := by
    refine Measure.le_hausdorffMeasure _ _ 1 one_pos fun s hs => ?_
    rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_le_iff (diameterUnit_pos _).ne'
      (diameterUnit_finite _),ENNReal.rpow_natCast]
    exact isodiametric (Metric.isBounded_iff_ediam_ne_top.mpr (lt_of_le_of_lt hs
      ENNReal.one_lt_top).ne)
  apply Measure.le_iff'.mpr
  intro s
  have hs := Measure.le_iff'.mp h s
  rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_le_iff (diameterUnit_pos _).ne'
    (diameterUnit_finite _)] at hs
  exact hs

theorem projection (K : Submodule ℝ E)
    (hK : Module.finrank ℝ K = Module.finrank ℝ E - 1) (s : Set E) :
    volume (K.orthogonalProjectionOnto '' s) ≤ surface E s := by
  refine (Measure.le_iff'.mp (volume_le_hausdorff (E := K)) _).trans ?_
  unfold surface
  dsimp only
  rw [smul_apply,smul_apply,hK,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hausdorffMeasure_orthogonalProjectionOnto_le K _ _ (by positivity))
    bot_le

end BPS.Perimeter
