module

public import BPS.Cost
public import Mathlib.Algebra.BigOperators.Fin

/-! Section 5: the directional derivative on the path graph. The dimension
is n+1, so there are n edges. The Moreau slope is the projection onto
[-τ,τ]. No smoothness or operator-norm estimate is assumed. -/

@[expose] public section
open Real
namespace BPS.Denoise
variable {n : ℕ}

noncomputable def edge (x : Fin (n+1) → ℝ) (i : Fin n) := x i.succ - x i.castSucc

theorem edge_energy (v : Fin (n+1) → ℝ) :
    (∑ i, (edge v i)^2) ≤ 4 * ∑ i, (v i)^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    show (edge v i)^2 ≤ 2*(v i.succ)^2 + 2*(v i.castSucc)^2 by
      unfold edge
      nlinarith [sq_nonneg (v i.succ + v i.castSucc)])
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  linarith [Fin.sum_univ_succ (fun i => (v i)^2), Fin.sum_univ_castSucc (fun i => (v i)^2),
    sq_nonneg (v 0),sq_nonneg (v (Fin.last n))]

noncomputable def slope (τ z : ℝ) := min τ (max (-τ) z)

theorem slope_inc (τ z v u : ℝ) (hu : 0 ≤ u) :
    0 ≤ v * (slope τ (z+u*v) - slope τ z) ∧
    v * (slope τ (z+u*v) - slope τ z) ≤ v^2*u := by
  have aux (x y : ℝ) (h : x ≤ y) : 0 ≤ slope τ y - slope τ x ∧
      slope τ y - slope τ x ≤ y-x := by
    unfold slope
    simp only [min_def,max_def]
    split_ifs <;> constructor <;> linarith
  rcases le_total 0 v with hv|hv
  · obtain ⟨hl,hr⟩ := aux z (z+u*v) (le_add_of_nonneg_right (mul_nonneg hu hv))
    exact ⟨mul_nonneg hv hl,by linarith only [mul_le_mul_of_nonneg_left hr hv]⟩
  obtain ⟨hl,hr⟩ := aux (z+u*v) z (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hu hv))
  constructor
  · exact mul_nonneg_of_nonpos_of_nonpos hv (by linarith)
  linarith only [mul_le_mul_of_nonpos_left hr hv]

noncomputable def wall (k : ℝ) (x v : Fin (n+1) → ℝ) (u : ℝ) :=
  k * ∑ i, v i * min (x i + u * v i) 0

noncomputable def directional (τ k : ℝ) (x v y : Fin (n+1) → ℝ) (u : ℝ) :=
  (∑ i, v i * (x i + u*v i - y i)) +
    (∑ i, edge v i * slope τ (edge x i + u*edge v i)) + wall k x v u

noncomputable def candidate (τ k : ℝ) (x v y : Fin (n+1) → ℝ) (u : ℝ) :=
  max (directional τ k x v y 0 + 5*(∑ i, (v i)^2)*u + (wall k x v u - wall k x v 0)) 0

theorem sandwich (τ : ℝ) {u k : ℝ} (hu : 0 ≤ u) (hk : 0 ≤ k)
    (x v y : Fin (n+1) → ℝ) :
    let q := ∑ i, (v i)^2
    let rate := max (directional τ k x v y u) 0
    rate ≤ candidate τ k x v y u ∧
    candidate τ k x v y u ≤ max (directional τ k x v y 0 + (5+k)*q*u) 0 ∧
    candidate τ k x v y u - rate ≤ 4*q*u := by
  let H := fun t : ℝ => ∑ i, edge v i * slope τ (edge x i + t*edge v i)
  have hh : 0 ≤ H u - H 0 ∧ H u - H 0 ≤ 4*(∑ i, (v i)^2)*u := by
    unfold H
    simp only [← Finset.sum_sub_distrib,← mul_sub,zero_mul,add_zero]
    refine ⟨Finset.sum_nonneg fun i _ => (slope_inc τ _ _ u hu).1,?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (edge_energy v) hu)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (slope_inc τ _ _ u hu).2
  have e : directional τ k x v y u = directional τ k x v y 0 +
      (wall k x v u-wall k x v 0) + (∑ i, (v i)^2)*u + (H u-H 0) := by
    have ea : (∑ i, v i * (x i + u*v i - y i)) =
        (∑ i, v i * (x i + 0*v i - y i)) + (∑ i, (v i)^2)*u := by
      rw [Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros; ring
    unfold directional H
    rw [ea]
    ring
  exact Cost.path (s := directional τ k x v y 0) (t := directional τ k x v y u)
    (z := wall k x v u - wall k x v 0) (Cost.wall x v hu hk).2
    (by linarith [hh.1]) (by linarith [hh.2])

end BPS.Denoise
