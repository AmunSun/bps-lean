module

public import BPS.Envelope
public import BPS.Mass

/-! Coordinate walls, integrated rates and the cost of independent restarts. -/

public section

namespace BPS.Cost
open Real

/-- Sum the wall increments in the actual dimension. -/
theorem wall {d : ℕ} (x v : Fin d → ℝ) {u k : ℝ} (hu : 0 ≤ u) (hk : 0 ≤ k) :
    let W := fun t : ℝ => k * ∑ i, v i * min (x i + t * v i) 0
    0 ≤ W u - W 0 ∧ W u - W 0 ≤ k * (∑ i, (v i)^2) * u := by
  dsimp
  simp only [zero_mul, add_zero, ← mul_sub, ← Finset.sum_sub_distrib]
  constructor
  · exact mul_nonneg hk (Finset.sum_nonneg fun i _ => (Envelope.wall_increment _ _ _ hu).1)
  · rw [mul_assoc, mul_comm (∑ i, (v i)^2)]
    rw [Finset.mul_sum _ _ u]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => (Envelope.wall_increment _ _ _ hu).2) hk

/-- Section 5. The cost of rejections uses ρ = 4, independent of k. -/
theorem path {s z q k u t : ℝ} (h : z ≤ k*q*u)
    (h1 : s+z+q*u ≤ t) (h2 : t ≤ s+z+5*q*u) :
    max t 0 ≤ max (s+5*q*u+z) 0 ∧
    max (s+5*q*u+z) 0 ≤ max (s+(5+k)*q*u) 0 ∧
    max (s+5*q*u+z) 0 - max t 0 ≤ 4*q*u := by
  have hm := Envelope.structured_sandwich s t z _ _ _ h h1 h2
  convert hm using 2 <;> ring_nf

/-- Appendix G, Step 1. Denominator estimate for d ≥ 16. -/
theorem face {d : ℝ} (hd : 16 ≤ d) :
    1/3 < exp (-(1/2) - 2/√(d-1)) := by
  have h : (3.8:ℝ) ≤ √(d-1) := by
    rw [le_sqrt (by norm_num) (by linarith)]
    linarith
  have hx : 2/√(d-1) ≤ 0.55 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he : exp (0.05) ≤ 1.06 := by
    have hl := add_one_le_exp (-(0.05:ℝ))
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at hl
    linarith
  have he' : exp (1/2 + 2/√(d-1)) < 3 := by
    apply lt_of_le_of_lt (exp_le_exp.mpr (by linarith : 1/2 + 2/√(d-1) ≤ 1+0.05))
    rw [exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  rw [← neg_add', exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (exp_pos _) he'

/-- Integrated rate in §E.8 from the compensated drift and two endpoint bounds. -/
theorem integrated {B Q T R : ℝ} (hb : 0 ≤ B) (ht : 0 ≤ T)
    (hc : R^2 ≤ T*Q) (hd : 2*Q ≤ 3*B*T) :
    R ≤ 2*T*√B := by
  have h : R^2 ≤ (2*T*√B)^2 := by
    rw [mul_pow, sq_sqrt hb]
    nlinarith [mul_le_mul_of_nonneg_left hd ht]
  exact le_of_sq_le_sq h (by positivity)

/-- Γ bounds the total load per unit time; J bounds Γ / √(βd).
    Explicit constant version of the last cost conversion. -/
theorem queries {d β a L G J T Γ N c C p : ℝ}
    (hd : 1 ≤ d) (ha : 0 < a) (hb : a ≤ β)
    (hl : 1 ≤ L) (hg : 0 ≤ G) (hj : 0 ≤ J)
    (ht : 0 ≤ T) (ht' : T ≤ G*√(d/a)*L)
    (hΓ : Γ ≤ J*√(β*d)) (hn : N ≤ c*(1+T*Γ))
    (hc : 0 ≤ c) (hC : 0 < C) (hp : 1/(2*C) ≤ p) :
    N / p ≤ 2*C*c*(1+G*J)*d*√(β/a)*L := by
  have hdp : 0 < d := by linarith
  have hbp := ha.trans_le hb
  have h1 : 1 ≤ √(β/a) := by
    rw [le_sqrt (by norm_num) (by positivity), le_div_iff₀ ha]
    linarith
  have h2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd h1) hl
  have hi : √(d/a)*√(β*d) = d*√(β/a) := by
    rw [← sqrt_mul (by positivity), show d/a*(β*d)=d^2*(β/a) by ring,
        sqrt_mul (by positivity), sqrt_sq hdp.le]
  have h3 := (mul_le_mul_of_nonneg_left hΓ ht).trans
    (mul_le_mul_of_nonneg_right ht' (show 0 ≤ J*√(β*d) by positivity))
  have h4 : 1+T*Γ ≤ (1+G*J)*d*√(β/a)*L := by
    linarith only [h2,h3,congrArg (fun x => G*J*L*x) hi]
  have pp := lt_of_lt_of_le (by positivity : 0 < 1/(2*C)) hp
  rw [div_le_iff₀ pp]
  rw [div_le_iff₀ (by positivity : 0 < 2*C)] at hp
  have h5 := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ c*((1+G*J)*d*√(β/a)*L) by positivity)
  linarith only [hn, h5, mul_le_mul_of_nonneg_left h4 hc]

end BPS.Cost
