module

public import BPS.OrthantBarrier

/-! The sharp example in 5.1(a), including the derivative at each face. -/
@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
namespace BPS.Orthant

noncomputable def piece (a b t : ℝ) := (if 0 < t then a else b)*t^2/2
noncomputable def grad (a b t : ℝ) := (if 0 < t then a else b)*t

variable {a b : ℝ} {d : ℕ}

theorem piece_deriv (ha : 0 < a) (hb : a ≤ b) (t : ℝ) :
    HasDerivAt (piece a b) (grad a b t) t := by
  have hd (u : ℝ) : HasDerivAt (fun s : ℝ => u*s^2/2) (u*t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul u).div_const 2 using 1
    ring
  rcases lt_trichotomy 0 t with ht|ht|ht
  · simp only [grad,ht,ite_true]
    apply (hd a).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [piece,hs]
  · subst t
    rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε hε
    have hbp := ha.trans_le hb
    filter_upwards [Metric.ball_mem_nhds 0 (show 0 < ε/b by positivity)] with s hs
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,lt_div_iff₀ hbp] at hs
    simp only [piece,grad,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,smul_zero,
      Real.norm_eq_abs]
    have hx := mul_le_mul_of_nonneg_right hs.le (abs_nonneg s)
    rw [mul_right_comm,← sq,sq_abs] at hx
    split <;> rw [abs_of_nonneg (by positivity)] <;>
      linarith only [hx,mul_le_mul_of_nonneg_right hb (sq_nonneg s),
        mul_nonneg ha.le (sq_nonneg s)]
  · simp only [grad,not_lt.mpr ht.le,ite_false]
    apply (hd b).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    simp [piece,not_lt.mpr hs.le]

theorem grad_lip (ha : 0 < a) (hb : a ≤ b) (s t : ℝ) :
    (grad a b s - grad a b t)^2 ≤ b^2*(s-t)^2 := by
  have aux (x y : ℝ) (h : y ≤ x) :
      0 ≤ grad a b x - grad a b y ∧ grad a b x - grad a b y ≤ b*(x-y) := by
    unfold grad
    split_ifs <;> constructor <;> nlinarith
  rw [← mul_pow]
  rcases le_total t s with h|h
  · exact pow_le_pow_left₀ (aux s t h).1 (aux s t h).2 2
  simpa only [mul_pow,sub_sq_comm (grad a b t),sub_sq_comm t] using
    pow_le_pow_left₀ (aux t s h).1 (aux t s h).2 2

noncomputable def exampleU (a b : ℝ) (x : Fin d → ℝ) := ∑ i, piece a b (x i)
noncomputable def exampleG (a b : ℝ) (x : Fin d → ℝ) (i : Fin d) := grad a b (x i)

theorem example_smooth (ha : 0 < a) (hb : a ≤ b) :
    Smooth (d := d) (exampleU a b) (exampleG a b) b := by
  constructor
  · intro x v t
    apply HasDerivAt.fun_sum (A := fun i s => piece a b (x i+s*v i))
    intro i _
    have ht : HasDerivAt (fun s : ℝ => x i+s*v i) (v i) t := by
      simpa using ((hasDerivAt_id' t).mul_const (v i)).const_add (x i)
    exact (piece_deriv ha hb _).comp t ht
  intro x y
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => grad_lip ha hb _ _

theorem sharp (ha : 0 < a) (hab : a ≤ b) :
    Smooth (d := d) (exampleU a b) (exampleG a b) b ∧
    (∀ x : Fin d → ℝ, (∀ i, 0 ≤ x i) → exampleU a b x = ∑ i, a*(x i)^2/2) ∧
    (∀ (x : Fin d → ℝ) i, x i = 0 → exampleG a b x i = 0) ∧
    Integrable (fun x : Fin d → ℝ => exp (-exampleU a b x)) ∧
    (∫ x : Fin d → ℝ, exp (-exampleU a b x)) / (Z a)^d = (1+1/√(b/a))^d := by
  refine ⟨example_smooth ha hab,?_,fun x i hi => by simp [exampleG,grad,hi],?_⟩
  · intro x hx
    apply Finset.sum_congr rfl
    intro i _
    rcases (hx i).eq_or_lt with hi|hi
    · simp [piece,← hi]
    simp [piece,hi]
  have hb := ha.trans_le hab
  have he : (∫ x : Fin d → ℝ, exp (-exampleU a b x)) = (Z a + Z b)^d := by
    have h (t : ℝ) : exp (-piece a b t) = twoSides a b t := by
      unfold piece twoSides bell; split <;> rfl
    simp_rw [exampleU,← Finset.sum_neg_distrib,Real.exp_sum,h]
    rw [integral_fintype_prod_volume_eq_pow (twoSides a b),Fintype.card_fin,twoSides_mass ha hb]
  have hz : 0 < Z a := by unfold Z; positivity
  refine ⟨Integrable.of_integral_ne_zero (he.trans_ne (by unfold Z; positivity)),?_⟩
  have hr : Z a / √(b/a) = Z b := by
    rw [Z,Z,← sqrt_div (by positivity),show π/(2*a)/(b/a) = π/(2*b) by field_simp]
  rw [he,div_eq_iff (by positivity),mul_comm,← mul_pow,mul_add,mul_one,
    ← mul_div_assoc,mul_one,hr]

end BPS.Orthant
