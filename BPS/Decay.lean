module

public import BPS.Rates
public import BPS.Energy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Integrating the scalar differential inequality and choosing a nonnegative horizon. -/

public section

namespace BPS.Decay

open Real Set

/-- The estimate is needed only on the positive half-line. -/
theorem dissipation_to_decay {H D : ℝ → ℝ} {k T : ℝ}
    (ht : 0 ≤ T) (hc : ContinuousOn H (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt H (D t) t)
    (hq : ∀ t, 0 < t → D t + k * H t ≤ 0) :
    H T ≤ H 0 * exp (-(k*T)) := by
  let f := fun t => H t * exp (k*t)
  have hf : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun t => D t * exp (k*t) + H t * (exp (k*t) * k))
    · exact hc.mul (by fun_prop)
    · rw [interior_Ici]
      intro t h
      have he : HasDerivAt (fun s => exp (k*s)) (exp (k*t)*k) t := by
        simpa using ((hasDerivAt_id' t).const_mul k).exp
      exact ((hd t h).mul he).hasDerivWithinAt
    · rw [interior_Ici]
      intro t h
      linarith only [mul_nonpos_of_nonpos_of_nonneg (hq t h) (exp_pos (k*t)).le]
  have hh := hf (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show T ∈ Ici 0 from ht) ht
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  simpa [f] using hh

/-- G.4. Dimensionless time. The right-hand side of (G.5) is the analytic input. -/
theorem parity {H D : ℝ → ℝ} {r y A K T M P : ℝ}
    (hr : 0 < r) (hy : 2*r < y) (ht : 0 ≤ T)
    (hrate : r*(K^2+y+A^2/y) ≤ 1)
    (hc : ContinuousOn H (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt H (D t) t)
    (hform : ∀ t, 0 < t → ∃ Z X Y B W : ℝ, W^2 ≤ Z^2 ∧
      r*Z^2-2*r^3*W^2+y*X^2+(y-2*r)*Y^2+B^2
      -2*r*Z*(A*X+K*B)-2*r*(y-2*r)*W*Y ≤ -D t-2*r*H t)
    (h0 : 2*H 0 ≤ (1+2*r^2)*M) (hT : (1-2*r^2)*P^2 ≤ 2*H T) :
    (1-2*r^2)*P^2 ≤ (1+2*r^2)*M * exp (-(2*r*T)) := by
  have hq (t : ℝ) (h : 0 < t) : D t + 2*r*H t ≤ 0 := by
    obtain ⟨Z,X,Y,B,W,hw,hl⟩ := hform t h
    linarith only [hl, Rates.dissipation Z X Y B W A K r y hr hy hw hrate]
  linarith only [hT, dissipation_to_decay ht hc hd hq,
    mul_le_mul_of_nonneg_right h0 (exp_pos (-(2*r*T))).le]

/-- Includes the zero horizon and zero initial error. -/
theorem horizon {k B ε T : ℝ} (hk : 0 < k) (he : 0 < ε)
    (ht : max 0 (log (B/ε)) / k ≤ T) :
    B * exp (-(k*T)) ≤ ε := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have hl := (le_max_right _ _).trans ((div_le_iff₀ hk).mp ht)
  by_cases h : 0 < B
  · have hh := exp_le_exp.mpr hl
    rw [exp_log (div_pos h he), div_le_iff₀ he] at hh
    simpa [mul_comm] using hh
  · exact (le_of_not_gt h).trans (by positivity)

end BPS.Decay
