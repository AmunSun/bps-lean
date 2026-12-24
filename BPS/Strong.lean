module

public import BPS.Flow
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Strong continuity of transport under almost sure convergence of readouts. -/

public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace BPS.Flow

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MetricSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : ℝ → X → Y} {G : X → Y} (h : ∀ t, MeasurePreserving (F t) μ ν)
    (k : MeasurePreserving G μ ν)

omit [SecondCountableTopology Y] in
theorem lift_limit_bounded (hp : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) (𝓝 0) (𝓝 (G x)))
    (g : BoundedContinuousFunction Y ℝ) :
    Tendsto (fun t => lift (h t) (BoundedContinuousFunction.toLp 2 ν ℝ g)) (𝓝 0)
      (𝓝 (lift k (BoundedContinuousFunction.toLp 2 ν ℝ g))) := by
  let H := fun t x => (g (F t x) - g (G x))^2
  have hm (t) : Measurable (H t) :=
    ((g.continuous.measurable.comp (h t).measurable).sub
      (g.continuous.measurable.comp k.measurable)).pow_const _

  have hd (t x) : ‖H t x‖ ≤ (2*‖g‖)^2 := by
    unfold H
    rw [Real.norm_eq_abs,abs_sq]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*‖g‖),← Real.norm_eq_abs,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))
  have hv : Tendsto (fun t => ∫ x, H t x ∂μ) (𝓝 0) (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2*‖g‖)^2)
      (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ (hd t)) (integrable_const _) ?_
    filter_upwards [hp] with x hx
    simpa [H] using (((g.continuous.tendsto _).comp hx).sub_const (g (G x))).pow 2
  let u := BoundedContinuousFunction.toLp 2 ν ℝ g
  have he (t) : ‖lift (h t) u - lift k u‖^2 = ∫ x, H t x ∂μ := by
    rw [square]
    apply integral_congr_ae
    have hu : ⇑u =ᵐ[ν] ⇑g := BoundedContinuousFunction.coeFn_toLp _ _ _ _
    filter_upwards [Lp.coeFn_sub (lift (h t) u) (lift k u),Lp.coeFn_compMeasurePreserving u (h t),
      Lp.coeFn_compMeasurePreserving u k,(h t).quasiMeasurePreserving.ae hu,
      k.quasiMeasurePreserving.ae hu] with x hx ha hb hc hd'
    rw [hx,Pi.sub_apply]
    exact congrArg (fun z : ℝ => z^2) (congrArg₂ (· - ·) (ha.trans hc) (hb.trans hd'))
  simp only [integral_zero] at hv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [← he,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hv.sqrt

theorem lift_limit (hp : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) (𝓝 0) (𝓝 (G x)))
    (g : Space ν) : Tendsto (fun t => lift (h t) g) (𝓝 0) (𝓝 (lift k g)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)
  obtain ⟨u,⟨v,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp (hd g) (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (lift_limit_bounded h k hp v) (ε/3)
    (by positivity)] with t ht
  let w := BoundedContinuousFunction.toLp 2 ν ℝ v
  apply lt_of_le_of_lt (dist_triangle4 _ (lift (h t) w) (lift k w) _)
  rw [(lift (h t)).isometry.dist_eq,(lift k).isometry.dist_eq,dist_comm w g]
  change dist g w < ε/3 at hu
  change dist (lift (h t) w) (lift k w) < ε/3 at ht
  linarith

theorem push_limit (hp : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) (𝓝 0) (𝓝 (G x)))
    (g : Space ν) : Tendsto (fun t => push (h t) (lift k g)) (𝓝 0) (𝓝 g) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp (lift_limit h k hp g) ε he] with t ht
  rw [dist_comm,dist_eq_norm_sub] at ht
  rw [dist_eq_norm_sub]
  have hf := contract (h t) (lift k g - lift (h t) g)
  rw [map_sub,push_lift] at hf
  exact hf.trans_lt ht

end BPS.Flow
