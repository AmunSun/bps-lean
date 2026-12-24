module

public import BPS.Shell
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §B.4. Removing the spatial cutoff and flattening the ellipsoid.
The local parallel-volume formula on a bounded patch is a separate input. -/

public section
open Filter MeasureTheory Real Set
open scoped Topology
namespace BPS.Variation

/-- The actual mass increment is the sum of the increments in disjoint annuli.
A bound uniform in small positive radii permits passage through this sum. -/
theorem remove_cutoff {φ : ℝ → ℝ} {piece : ℝ → ℕ → ℝ} {J major : ℕ → ℝ}
    (hs : Summable major)
    (hlocal : ∀ k, Tendsto (fun r => piece r k / r) (𝓝[>] 0) (𝓝 (J k)))
    (hbound : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ k, ‖piece r k / r‖ ≤ major k)
    (hpieces : ∀ᶠ r in 𝓝[>] (0:ℝ), φ r - φ 0 = ∑' k, piece r k) :
    HasDerivWithinAt φ (∑' k, J k) (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply (tendsto_tsum_of_dominated_convergence
    (f := fun r k => piece r k / r) hs hlocal hbound).congr'
  filter_upwards [hpieces] with r hr
  rw [slope_def_field, sub_zero, hr, tsum_div_const]

/-- The two coordinates are the weighted horizontal and vertical components
of the normal, including the density of surface measure in the chosen chart. -/
noncomputable def flux {X : Type*} [MeasurableSpace X] (σ : Measure X)
    (u v : X → ℝ) (δ : ℝ) := ∫ z, √((u z)^2+(δ*v z)^2) ∂σ

theorem flatten {X : Type*} [MeasurableSpace X] {σ : Measure X} {u v : X → ℝ}
    (hu : Integrable u σ) (hv : Integrable v σ) :
    Tendsto (flux σ u v) (𝓝[>] 0) (𝓝 (∫ z, |u z| ∂σ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun δ z => √((u z)^2+(δ*v z)^2)) (fun z => |u z|+|v z|) ?_ ?_
    (hu.abs.add hv.abs) ?_
  · exact Eventually.of_forall fun δ =>
      ((hu.aemeasurable.pow_const 2).add
        ((hv.aemeasurable.const_mul δ).pow_const 2)).sqrt.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with δ hd hd'
    have hd0 : 0 < δ := hd
    have hd1 : δ < 1 := hd'
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), sqrt_le_left (by positivity)]
    rw [mul_pow]
    nlinarith [sq_abs (u z), sq_abs (v z), mul_nonneg (abs_nonneg (u z)) (abs_nonneg (v z)),
      mul_le_mul_of_nonneg_right (show δ^2 ≤ 1 by nlinarith) (sq_nonneg (v z))]
  · refine ae_of_all _ fun z => ?_
    have ht : Continuous (fun δ : ℝ => √((u z)^2+(δ*v z)^2)) := by fun_prop
    simpa [sqrt_sq_eq_abs] using ht.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto

/-- The sandwich for the masses suffices without differentiability of the
horizontal mass. Lower and upper comparisons may use different δ. -/
theorem squeeze_log {φ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {J : ℝ → ℝ} {L scale : ℝ}
    (h0 : 0 < φ 0) (hj : Tendsto J (𝓝[>] 0) (𝓝 L))
    (heq : ∀ δ ∈ Ioc (0:ℝ) 1, F δ 0 = φ 0)
    (hd : ∀ δ ∈ Ioc (0:ℝ) 1, HasDerivWithinAt (F δ) (J δ) (Ioi 0) 0)
    (hb : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < φ r ∧ φ r ≤ F δ r ∧ F δ r ≤ exp (δ*scale*r)*φ r) :
    HasDerivWithinAt (fun r => log (φ r)) (L/φ 0) (Ioi 0) 0 := by
  have hδ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc (0:ℝ) 1 :=
    Ioc_mem_nhdsGT (by norm_num)
  have hs (δ) (h : δ ∈ Ioc (0:ℝ) 1) :
      Tendsto (slope (fun r => log (F δ r)) 0) (𝓝[>] 0) (𝓝 (J δ/φ 0)) := by
    have hl := (hd δ h).log (by rw [heq δ h]; exact h0.ne')
    rw [heq δ h, hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hl
    exact hl
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · have ht : Tendsto (fun δ => J δ/φ 0 - δ*scale) (𝓝[>] 0) (𝓝 (L/φ 0)) := by
      simpa using (hj.div_const (φ 0)).sub
        ((show Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).mul_const scale)
    obtain ⟨δ,h,hlt⟩ := (hδ.and (ht.eventually (lt_mem_nhds hl))).exists
    have hl' : l+δ*scale < J δ/φ 0 := by linarith
    filter_upwards [hb δ h, (hs δ h).eventually (lt_mem_nhds hl'), self_mem_nhdsWithin]
      with r hr hlr hr0
    have hr' : 0 < r := hr0
    have hh := log_le_log (hr.1.trans_le hr.2.1) hr.2.2
    rw [log_mul (exp_pos _).ne' hr.1.ne', log_exp] at hh
    rw [slope_def_field,sub_zero,heq δ h,lt_div_iff₀ hr'] at hlr
    rw [slope_def_field,sub_zero,lt_div_iff₀ hr']
    linarith
  · obtain ⟨δ,h,hlt⟩ := (hδ.and ((hj.div_const (φ 0)).eventually (gt_mem_nhds hu))).exists
    filter_upwards [hb δ h, (hs δ h).eventually (gt_mem_nhds hlt), self_mem_nhdsWithin]
      with r hr hur hr0
    have hr' : 0 < r := hr0
    rw [slope_def_field,sub_zero,heq δ h,div_lt_iff₀ hr'] at hur
    rw [slope_def_field,sub_zero,div_lt_iff₀ hr']
    linarith [log_le_log hr.1 hr.2.1]

/-- Local parallel volume data. The annuli start at index 3 in the majorant;
the shift in the exponential is absorbed into C. The bounds may depend on δ. -/
structure Collar (F : ℝ → ℝ) (J : ℝ) where
  piece : ℝ → ℕ → ℝ
  area : ℕ → ℝ
  degree : ℕ
  C : ℝ
  decay : ℝ
  pos : 0 < decay
  split : ∀ᶠ r in 𝓝[>] (0:ℝ), F r - F 0 = ∑' k, piece r k
  steiner : ∀ k, Tendsto (fun r => piece r k / r) (𝓝[>] 0) (𝓝 (area k))
  total : (∑' k, area k) = J
  tail : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ k, ‖piece r k / r‖ ≤
    C * (((k+3 : ℕ) : ℝ)^degree * exp (-decay * (↑(k+3 : ℕ) : ℝ)))

theorem Collar.derivative {F : ℝ → ℝ} {J : ℝ} (c : Collar F J) :
    HasDerivWithinAt F J (Ioi 0) 0 := by
  have hs := (summable_nat_add_iff 3).mpr (summable_pow_mul_exp_neg_nat_mul c.degree c.pos)
  rw [← c.total]
  exact remove_cutoff (hs.mul_left c.C) c.steiner c.tail c.split

/-- Both normal components include the radial scale. The first variation of
the horizontal mass is a conclusion, not part of the collar data. -/
theorem horizontal {X : Type*} [MeasurableSpace X] {σ : Measure X} {u v : X → ℝ}
    {φ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {scale : ℝ}
    (hu : Integrable u σ) (hv : Integrable v σ) (hz : 0 < φ 0)
    (h0 : ∀ δ ∈ Ioc (0:ℝ) 1, F δ 0 = φ 0)
    (patch : ∀ δ ∈ Ioc (0:ℝ) 1, Collar (F δ) (flux σ u v δ))
    (hb : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < φ r ∧ φ r ≤ F δ r ∧ F δ r ≤ exp (δ*scale*r)*φ r) :
    HasDerivWithinAt (fun r => log (φ r)) ((∫ z, |u z| ∂σ)/φ 0) (Ioi 0) 0 :=
  squeeze_log hz (flatten hu hv) h0 (fun δ h => (patch δ h).derivative) hb

end BPS.Variation
