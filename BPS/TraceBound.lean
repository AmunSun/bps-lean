module

public import BPS.SecondOrder

/-! The rank-one correction to a Gaussian quadratic form. -/

public section
open Finset
namespace BPS.SecondOrder

variable {ι : Type*} [Fintype ι]

theorem subtract_square (H P : ι → ℝ) (t : ℝ) :
    (∑ i, (H i - t * P i)^2) =
      (∑ i, H i^2) - 2*t*(∑ i, H i * P i) + t^2*(∑ i, P i^2) := by
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Coordinate-free in the choice of the unit vector u. No basis change,
symmetry of H, or lower bound on a nonzero gradient is needed. -/
theorem trace_bound (H : ι → ι → ℝ) (u : ι → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    (∑ i, ∑ j, (H i j - (∑ k, H k k) * (u i * u j)) ^ 2) ≤
      (Fintype.card ι : ℝ) * (∑ i, ∑ j, H i j ^ 2) := by
  classical
  let P := fun p : ι × ι => u p.1 * u p.2
  let I := fun p : ι × ι => if p.1 = p.2 then (1:ℝ) else 0
  let A := Function.uncurry H
  have hP : ∑ p, P p ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [P,mul_pow,← mul_sum,hu,mul_one]
  have hd (F : ι × ι → ℝ) : (∑ p, F p * I p) = ∑ i, F (i,i) := by
    rw [Fintype.sum_prod_type]
    simp [I]
  have hI : ∑ p, I p ^ 2 = (Fintype.card ι : ℝ) := by
    simp_rw [sq,hd]
    simp [I]
  have hIP : ∑ p, I p * P p = 1 := by
    simp_rw [mul_comm (I _) _,hd]
    simpa only [P,sq] using hu
  have he : ∑ p, (I p - P p)^2 = (Fintype.card ι : ℝ) - 1 := by
    have hl := subtract_square I P 1
    simp only [hI,hP,hIP,one_mul] at hl
    linarith only [hl]
  have h := sum_mul_sq_le_sq_mul_sq univ A (fun p => I p - P p)
  simp only [he,mul_sub,sum_sub_distrib,hd] at h
  let t := ∑ k, H k k
  have hh : (∑ p, (A p - t * P p)^2) ≤ (Fintype.card ι : ℝ) * (∑ p, A p^2) := by
    rw [subtract_square,hP]
    change (t - ∑ p, A p * P p)^2 ≤ _ at h
    linarith only [h,sq_nonneg (∑ p, A p * P p)]
  simpa only [Fintype.sum_prod_type,A,Function.uncurry,t,P] using hh


/-- Pointwise Young bound with the coefficient needed to integrate Bochner.
The second case covers a vanishing normal. -/
theorem corrected_square (H : ι → ι → ℝ) (u : ι → ℝ)
    (hu : (∑ i, u i ^ 2) = 1 ∨ u = 0) (t s : ℝ) (hs : 0 < s)
    (hd : s^2 = (Fintype.card ι : ℝ)) (hs' : 1 ≤ s^2) :
    (∑ i, ∑ j, (H i j - ((∑ k, H k k) + t) * (u i * u j)) ^ 2) ≤
      (1+s) * (s * (∑ i, ∑ j, H i j^2) + t^2) := by
  let A := fun i j => H i j - (∑ k, H k k) * (u i * u j)
  let B := fun i j => t * (u i * u j)
  have ha : (∑ i, ∑ j, A i j ^ 2) ≤ s^2 * (∑ i, ∑ j, H i j^2) := by
    rcases hu with h | rfl
    · rw [hd]
      exact trace_bound H u h
    simp only [A,Pi.zero_apply,mul_zero,sub_zero]
    exact le_mul_of_one_le_left (by positivity) hs'
  have hb : (∑ i, ∑ j, B i j ^ 2) ≤ t^2 := by
    rcases hu with h | rfl
    · simp only [B,mul_pow,← mul_sum,h,mul_one,le_refl]
    simp [B,sq_nonneg]
  have h₁ : s*(∑ i, ∑ j, (A i j-B i j)^2) ≤
      (1+s)*((∑ i, ∑ j, A i j^2) + s*(∑ i, ∑ j, B i j^2)) := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    linarith only [sq_nonneg (A i j + s*B i j)]
  have he (i j) : H i j - ((∑ k, H k k) + t) * (u i * u j) = A i j-B i j := by
    unfold A B
    ring
  simp_rw [he]
  apply le_of_mul_le_mul_left _ hs
  refine h₁.trans ((mul_le_mul_of_nonneg_left (add_le_add ha
    (mul_le_mul_of_nonneg_left hb hs.le)) (by positivity : 0 ≤ 1+s)).trans_eq ?_)
  ring

end BPS.SecondOrder
