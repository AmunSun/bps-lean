module

public import BPS.Mass

/-! Splitting a smoothing budget between two blocks and shifting the acceptance weight. -/

public section

open Real
namespace BPS.Scales

/-- Proposal scales, proximal branch. A zero modulus means that block is retained:
    its theoretical contribution is zero, not an actual call at scale zero. -/
theorem allocation {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hs : 0 < A+L) :
    let θ := A/(A+L)
    0 ≤ θ ∧ θ ≤ 1 ∧
    (if A = 0 then 0 else A^2/(2*θ)) +
      (if L = 0 then 0 else L^2/(2*(1-θ))) = (A+L)^2/2 := by
  dsimp only
  refine ⟨by positivity, (div_le_iff₀ hs).mpr (by linarith), ?_⟩
  have h : 1 - A/(A+L) = L/(A+L) := by field_simp; ring
  rw [h]
  have term (t : ℝ) :
      (if t = 0 then 0 else t^2/(2*(t/(A+L)))) = t*(A+L)/2 := by
    split
    next ht => simp [ht]
    next ht => field_simp
  rw [term A, term L]
  ring

/-- Proposal scales, equality case and minimality within the two Moreau bounds. -/
theorem optimal {A L θ : ℝ} (ht : 0 < θ) (hu : θ < 1) :
    (A+L)^2/2 ≤ A^2/(2*θ)+L^2/(2*(1-θ)) := by
  have h : 0 < 1-θ := by linarith
  field_simp
  nlinarith [sq_nonneg (A-(A+L)*θ)]

/-- The bounded-perturbation premise follows from both block gaps. -/
theorem bounded_gap {f g fe ge θ : ℝ} (hf : f-fe ∈ Set.Icc (0:ℝ) θ)
    (hg : g-ge ∈ Set.Icc (0:ℝ) (1-θ)) :
    0 ≤ (f+g)-(fe+ge) ∧ (f+g)-(fe+ge) ≤ 1 ∧
      exp (-(f+g)) ≤ exp (-(fe+ge)) ∧ exp (-(fe+ge)) ≤ exp 1 * exp (-(f+g)) := by
  rw [← exp_add, exp_le_exp, exp_le_exp]
  obtain ⟨hf0,hf1⟩ := hf
  obtain ⟨hg0,hg1⟩ := hg
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- On the domain, Vη ≤ V+1. Off it the weight is defined to be zero. -/
theorem shifted_weight {V U : ℝ} (h : U ≤ V+1) :
    let p := exp (-1)*exp (-(V-U))
    0 < p ∧ p ≤ 1 ∧ p * exp (-U) = exp (-1)*exp (-V) := by
  dsimp only
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← exp_add, exp_le_one_iff]
    linarith
  · rw [mul_assoc, ← exp_add, show -(V-U) + -U = -V by ring]

/-- Weight bound after the residual mass comparison. -/
theorem shifted_acceptance {Z S U Δ : ℝ} (hu : 0 < U)
    (hs : S ≤ Z) (hr : U ≤ 2*exp Δ*S) :
    1/(2*exp (1+Δ)) ≤ Z/(exp 1*U) := by
  rw [exp_add, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := hr.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos 1).le]

end BPS.Scales
