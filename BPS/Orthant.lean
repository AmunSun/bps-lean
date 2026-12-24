module

public import BPS.Mass
public import Mathlib.Tactic.Positivity

/-! Sign pairing on lists, a pointwise product bound and a quadratic obstruction. -/

public section

open Real
namespace BPS.Orthant

/-- Total unnormalized density over the 2^n signs of the listed coordinates.
A function on lists lets us add a coordinate at the front. -/
noncomputable def signs (F : List ℝ → ℝ) : List ℝ → ℝ
  | [] => F []
  | t :: ts => signs (fun xs => F (t :: xs)) ts +
      signs (fun xs => F (-t :: xs)) ts

theorem add (F G : List ℝ → ℝ) (ts : List ℝ) :
    signs (fun xs => F xs + G xs) ts = signs F ts + signs G ts := by
  induction ts generalizing F G with
  | nil => rfl
  | cons t ts ih =>
    simp only [signs, ih]
    ring

theorem nonneg (F : List ℝ → ℝ) (ts : List ℝ) (h : ∀ xs, 0 ≤ F xs) :
    0 ≤ signs F ts := by
  induction ts generalizing F with
  | nil => exact h []
  | cons t ts ih => exact add_nonneg (ih _ (fun _ => h _)) (ih _ (fun _ => h _))

theorem pair {x y z : ℝ} (h : x+y ≤ 2*z) :
    2 * exp (-z) ≤ exp (-x) + exp (-y) := by
  have he := exp_le_exp.mpr (show -z ≤ -x/2 + -y/2 by linarith)
  rw [exp_add] at he
  have hx : exp (-x/2)^2 = exp (-x) := by rw [sq, ← exp_add]; ring_nf
  have hy : exp (-y/2)^2 = exp (-y) := by rw [sq, ← exp_add]; ring_nf
  nlinarith [sq_nonneg (exp (-x/2) - exp (-y/2))]

theorem mono (F G : List ℝ → ℝ) (ts : List ℝ) (h : ∀ xs, F xs ≤ G xs) :
    signs F ts ≤ signs G ts := by
  induction ts generalizing F G with
  | nil => exact h []
  | cons t ts ih =>
    exact add_le_add (ih _ _ (fun _ => h _)) (ih _ _ (fun _ => h _))

theorem mul (c : ℝ) (F : List ℝ → ℝ) (ts : List ℝ) :
    signs (fun xs => c * F xs) ts = c * signs F ts := by
  induction ts generalizing F with
  | nil => rfl
  | cons t ts ih => simp only [signs, ih, mul_add]

/-- Theorem 5.1(b). Pair the two signs of one coordinate at a time.
    L records the positive or zero prefix. The smoothness input is only used
    at coordinate midpoints and applies to nonseparable potentials. -/
theorem barrier (U : List ℝ → ℝ) (a b : ℝ)
    (dom : ∀ xs : List ℝ, (∀ t ∈ xs, 0 ≤ t) →
      U xs ≤ (xs.map (fun t => a*t^2/2)).sum)
    (mid : ∀ (L R : List ℝ) (t : ℝ),
      U (L ++ t :: R) + U (L ++ (-t) :: R) ≤ 2 * (U (L ++ 0 :: R) + b*t^2/2))
    (L ts : List ℝ) (hl : ∀ t ∈ L, 0 ≤ t) (ht : ∀ t ∈ ts, 0 ≤ t) :
    exp (-(L.map (fun t => a*t^2/2)).sum) *
      (ts.map (fun t => max (exp (-(a*t^2/2))) (2*exp (-(b*t^2/2))))).prod ≤
    signs (fun xs => exp (-U (L ++ xs))) ts := by
  induction ts generalizing L with
  | nil => simpa [signs] using exp_le_exp.mpr (neg_le_neg (dom L hl))
  | cons t ts ih =>
    have hn : 0 ≤ t := ht t (by simp)
    have ht' : ∀ u ∈ ts, 0 ≤ u := fun u hu => ht u (by simp [hu])
    have hp := ih (L ++ [t]) (by simp only [List.mem_append, List.mem_singleton]; grind) ht'
    have hz := ih (L ++ [0]) (by simp only [List.mem_append, List.mem_singleton]; grind) ht'
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      neg_add, exp_add, List.append_assoc, List.singleton_append] at hp hz
    simp only [List.map_cons, List.prod_cons, signs]
    rcases le_total (2*exp (-(b*t^2/2))) (exp (-(a*t^2/2))) with h|h
    · rw [max_eq_left h, ← mul_assoc]
      exact hp.trans (le_add_of_nonneg_right (nonneg _ _ (fun _ => (exp_pos _).le)))
    · rw [max_eq_right h, ← add]
      simp at hz
      have h1 := mul_le_mul_of_nonneg_left hz
        (show 0 ≤ 2 * exp (-(b*t^2/2)) by positivity)
      apply le_trans _ ((mul (2*exp (-(b*t^2/2))) (fun xs => exp (-U (L ++ 0 :: xs))) ts).ge.trans
        (mono _ _ _ ?_))
      · linarith only [h1]
      · intro xs
        have hh := pair (mid L xs t)
        rw [neg_add, exp_add] at hh
        linarith only [hh]

/-- Linear growth already gives the quadratic obstruction at a fixed mass budget. -/
theorem quadratic {d : ℕ} {c κ M : ℝ} (hc : 0 < c) (hk : 0 < κ) (hm : 1 < M)
    (h : (1 + c/√κ)^d ≤ M) : (d*c/(M-1))^2 ≤ κ := by
  have h1 := one_add_mul_le_pow (show -2 ≤ c/√κ by linarith [show 0 < c/√κ by positivity]) d
  have hl : (d:ℝ)*c/√κ ≤ M-1 := by
    rw [mul_div_assoc]
    linarith
  rw [div_le_iff₀ (by positivity : 0 < √κ)] at hl
  have hy : (d:ℝ)*c/(M-1) ≤ √κ := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hd : 0 < M-1 := by linarith
  simpa [sq_sqrt hk.le] using pow_le_pow_left₀ (by positivity) hy 2

end BPS.Orthant
