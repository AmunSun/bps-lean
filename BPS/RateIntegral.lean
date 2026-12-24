module
public import BPS.Conditional
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Integration by parts against a measurable hazard. -/
@[expose] public section
open Real MeasureTheory Set
namespace BPS.Blocks.Gate

theorem survival_test {w F H : ℝ → ℝ} {γ T : ℝ}
    (hi : IntervalIntegrable w volume 0 T)
    (hd : ∀ t, HasDerivAt F (H t) t) (hc : Continuous H) :
    let A := fun t => exp (-(γ*t + ∫ u in (0:ℝ)..t, w u))
    let J := fun t => A t * (H t - (γ+w t)*F t)
    IntervalIntegrable J volume 0 T ∧
    (∫ t in (0:ℝ)..T, J t) = A T * F T - A 0 * F 0 := by
  intro A J
  let g := fun t => -(γ*t + ∫ u in (0:ℝ)..t, w u)
  have hγ : ContDiff ℝ 1 (fun t : ℝ => γ*t) := by fun_prop
  have hg : AbsolutelyContinuousOnInterval g 0 T :=
    (hγ.contDiffOn.absolutelyContinuousOnInterval.add
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))).neg
  obtain ⟨r,hr⟩ := (isCompact_uIcc.image_of_continuousOn hg.continuousOn).isBounded.subset_closedBall 0
  obtain ⟨K,hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0:ℝ) r) (isCompact_closedBall _ _)
  have hA : AbsolutelyContinuousOnInterval A 0 T :=
    hK.comp_absolutelyContinuousOnInterval (fun x hx => hr ⟨x,hx,rfl⟩) hg
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt, by rwa [show deriv F = H from funext fun t => (hd t).deriv]⟩
  have ha := hA.fun_mul (hF.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := T))
  have he : ∀ᵐ t, t ∈ uIoc 0 T → deriv (fun x => A x * F x) t = J t := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hi] with t ht h
    have hu : HasDerivAt (fun v : ℝ => γ*v) γ t := by
      simpa using (hasDerivAt_id' t).const_mul γ
    have hx := (hu.add (ht (uIoc_subset_uIcc h) 0 (by simp))).neg.exp.mul (hd t)
    change deriv (fun x => exp (-(γ*x + ∫ u in (0:ℝ)..x, w u)) * F x) t = _
    exact hx.deriv.trans (by simp only [Pi.neg_apply,Pi.add_apply,J,A]; ring)

  exact ⟨ha.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr he),
    (intervalIntegral.integral_congr_ae he).symm.trans ha.integral_deriv_eq_sub⟩

end BPS.Blocks.Gate
