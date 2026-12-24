module

public import BPS.OrthantScale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A rational lower certificate for the constant in 5.1(b). -/
public section
open Real MeasureTheory Set
namespace BPS.Orthant

theorem exp_lower {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120 ≤ exp (-x) := by
  let P := fun t : ℝ => 1 - t + t^2/2 - t^3/6 + t^4/24 - t^5/120
  let F := fun t => exp t * P t
  have hd (t : ℝ) : HasDerivAt F (-exp t*t^5/120) t := by
    have h := hasDerivAt_id' t
    have he := (Real.hasDerivAt_exp t).mul ((((((h.const_sub 1).add
      ((h.pow 2).div_const 2)).sub ((h.pow 3).div_const 6)).add
      ((h.pow 4).div_const 24)).sub ((h.pow 5).div_const 120)))
    convert he using 1
    simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    ring
  have hanti : AntitoneOn F (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv,neg_mul,neg_div]
    exact neg_nonpos.mpr (by positivity)
  have h := hanti (show (0:ℝ) ∈ Ici 0 from le_rfl) (mem_Ici.mpr hx) hx
  have h0 : F 0 = 1 := by norm_num [F,P]
  rw [h0] at h
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact h

theorem gain_gt : 0.582 < gain := by
  let f := fun t : ℝ => 2*bell 1 t-1
  let L := fun t : ℝ => 1-t^2+t^4/4-t^6/24+t^8/192-t^10/1920
  let A := fun t : ℝ => t-t^3/3+t^5/20-t^7/168+t^9/1728-t^11/21120
  have hd (t : ℝ) : HasDerivAt A (L t) t := by
    have h := hasDerivAt_id' t
    have he := ((((h.sub ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 20)).sub
      ((h.pow 7).div_const 168)).add ((h.pow 9).div_const 1728)).sub ((h.pow 11).div_const 21120)
    convert he using 1
    unfold L
    ring
  have hlo : 1.17 ≤ cut := by
    rw [cut,le_sqrt (by norm_num) (by linarith [log_two_gt_d9])]
    linarith [log_two_gt_d9]
  have hc : Continuous f := by unfold f bell; fun_prop
  have ha : Continuous L := by unfold L; fun_prop
  have hle : (∫ t in (0:ℝ)..1.17, L t) ≤ ∫ t in (0:ℝ)..cut, f t := by
    calc
      _ ≤ ∫ t in (0:ℝ)..1.17, f t := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (ha.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
        intro t _
        unfold L f bell
        linarith only [exp_lower (show 0 ≤ 1*t^2/2 by positivity)]
      _ ≤ _ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 1.17) (hc.intervalIntegrable 1.17 cut)]
        refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hlo ?_)
        intro t ht
        have h := pow_le_pow_left₀ (by linarith [ht.1] : 0 ≤ t) ht.2 2
        rw [cut,sq_sqrt (by linarith [log_two_gt_d9])] at h
        have e : exp (-log 2) ≤ bell 1 t := exp_le_exp.mpr (by linarith)
        rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2)] at e
        unfold f
        linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (ha.intervalIntegrable _ _)] at hle
  have hp : 0.7978 ≤ √(2/π) := by
    rw [le_sqrt (by norm_num) (by positivity),le_div_iff₀ pi_pos]
    linarith [pi_lt_d4]
  exact lt_of_lt_of_le (by norm_num [A]) (mul_le_mul hp hle (by norm_num [A]) (sqrt_nonneg _))

end BPS.Orthant
