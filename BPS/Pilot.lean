module

public import BPS.Reduction

/-! Deterministic implications of the pilot good event and an explicit tail bound. -/

public section

namespace BPS.Pilot

open Real

/-- Auxiliary pilot bound on the simultaneous good event. The data can be imagined sampled in advance. -/
theorem first_success (p q : ℕ → ℝ) {C : ℝ} (hc : 0 < C)
    (he : ∀ k, |q k - p k| ≤ 1/(4*C)) (N : ℕ) (hn : 1/C ≤ p N) :
    ∃ k ≤ N, 1/(2*C) ≤ p k ∧ 3/(4*C) ≤ q k ∧ ∀ i < k, q i < 3/(4*C) := by
  have h : ∃ k, 3/(4*C) ≤ q k :=
    ⟨N, (Reduction.adaptive_halving_sound_and_complete hc (he N)).2 hn⟩
  have hm := Nat.find_spec h
  exact ⟨Nat.find h, Nat.find_min' h
    ((Reduction.adaptive_halving_sound_and_complete hc (he N)).2 hn),
    (Reduction.adaptive_halving_sound_and_complete hc (he _)).1 hm,
    hm, fun _ hi => lt_of_not_ge (Nat.find_min h hi)⟩

theorem cap {p C δ : ℝ} {n : ℕ} (hc : 0 < C) (hd : 0 < δ)
    (hp : 1/(4*C) ≤ p) (hp' : p ≤ 1) (hn : 4*C*log (1/δ) ≤ n) :
    (1-p)^n ≤ δ := by
  have h : 1-p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr hp') h n).trans
  rw [← exp_nat_mul, ← log_le_log_iff (exp_pos _) hd, log_exp]
  rw [one_div, log_inv] at hn
  rw [div_le_iff₀ (by positivity : 0 < 4*C)] at hp
  apply le_of_mul_le_mul_left _ (show 0 < 4*C by positivity)
  linarith only [hn,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) n)]

/-- A center restricted to the nonnegative half-line misses this polytope. -/
theorem negative_interval :
    (∃ x r : ℝ, 0 < r ∧ x+r ≤ -1 ∧ -x+r ≤ 2) ∧
    ¬ ∃ x r : ℝ, 0 ≤ x ∧ 0 ≤ r ∧ x+r ≤ -1 ∧ -x+r ≤ 2 := by
  constructor
  · exact ⟨-3/2,1/2,by norm_num⟩
  · rintro ⟨x,r,hx,hr,h,_⟩
    linarith

end BPS.Pilot
