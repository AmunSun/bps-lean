module

public import BPS.PathMarginal
public import BPS.PathRate

/-! The concrete path block, in orthonormal coordinates. -/
@[expose] public section
open Real Set
open scoped RealInnerProductSpace
namespace BPS.Denoise
open Moreau

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    {b : Blocks E D} {n : ℕ}

structure Path (b : Blocks E D) (u : OrthonormalBasis (Fin (n+1)) ℝ E)
    (v : OrthonormalBasis (Fin n) ℝ D) : Prop where
  dimension : 16 ≤ ((n+1:ℕ):ℝ)
  signal : ∀ i, ⟪u i,b.o⟫ ∈ Icc (0:ℝ) 1
  diff : ∀ x j, ⟪v j,b.K x⟫ = ⟪u j.succ,x⟫ - ⟪u j.castSucc,x⟫
  tv : ∀ z, b.f z = (1/√(n:ℝ))*∑ j, |⟪v j,z⟫|
  orthant : ∀ x, x ∈ b.S ↔ ∀ j, 0 ≤ ⟪u j,x⟫
  zero : ∀ x ∈ b.S, b.h x = 0
  L : b.L = 1
  alpha : b.α = 1
  perimeter : b.P = 3*((n+1:ℕ):ℝ)

variable {u : OrthonormalBasis (Fin (n+1)) ℝ E} {v : OrthonormalBasis (Fin n) ℝ D}

omit [CompleteSpace D] [FiniteDimensional ℝ E] in
theorem Path.norm (p : Path b u v) : ‖b.K‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← v.sum_sq_norm_inner_right,← u.sum_sq_norm_inner_right]
  simp only [Real.norm_eq_abs,sq_abs,p.diff]
  norm_num
  exact edge_energy (fun j => ⟪u j,x⟫)

omit [CompleteSpace D] [FiniteDimensional ℝ E] in
theorem Path.scales (p : Path b u v) :
    b.L^2*‖b.K‖^2 + b.α ≤ 5 ∧ b.B = 36*((n+1:ℕ):ℝ)^2 := by
  rw [p.L,p.alpha,Blocks.B,p.perimeter,p.alpha]
  constructor
  · nlinarith [p.norm,norm_nonneg b.K]
  rw [max_eq_left (by nlinarith [p.dimension])]
  ring

omit [CompleteSpace D] [FiniteDimensional ℝ E] in
theorem Path.incident (p : Path b u v) (i : Fin (n+1)) :
    (∑ j, |⟪v j,b.K (u i)⟫|) ≤ 2 := by
  let a := fun j => |⟪u j,u i⟫|
  have ha : (∑ j, a j) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [a,u.orthonormal.norm_eq_one]
    · intro j _ hj
      simp [a,u.orthonormal.2 hj]
    simp
  have hh : (∑ j, |⟪v j,b.K (u i)⟫|) ≤ ∑ j : Fin n, (a j.succ+a j.castSucc) := by
    apply Finset.sum_le_sum
    intro j _
    rw [p.diff]
    exact abs_sub _ _
  rw [Finset.sum_add_distrib] at hh
  have hp (j) : 0 ≤ a j := abs_nonneg _
  linarith [Fin.sum_univ_succ a,Fin.sum_univ_castSucc a,hp 0,hp (Fin.last n)]

theorem Path.edge_slope (p : Path b u v) (i : Fin (n+1)) (x : E) :
    ⟪u i,b.K.adjoint (grad b.p (b.L^2) (b.K x))⟫ ≤ 1 := by
  let z := b.p (b.K x)
  have hs := b.first.support (b.K x) (mem_univ (z+b.K (u i)))
  change ⟪grad b.p (b.L^2) (b.K x),z+b.K (u i)-z⟫ ≤ b.f (z+b.K (u i))-b.f z at hs
  rw [add_sub_cancel_left,p.tv,p.tv,← mul_sub,← Finset.sum_sub_distrib] at hs
  rw [real_inner_comm,ContinuousLinearMap.adjoint_inner_left]
  have hn : 4 ≤ (n:ℝ) := by
    have hd := p.dimension
    push_cast at hd
    linarith
  refine hs.trans ?_
  have hh := p.incident i
  have ht := (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    show |⟪v j,z+b.K (u i)⟫|-|⟪v j,z⟫| ≤ |⟪v j,b.K (u i)⟫| by
      rw [inner_add_right]
      linarith [abs_add_le ⟪v j,z⟫ ⟪v j,b.K (u i)⟫]).trans hh
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1/√(n:ℝ))).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (sqrt_pos.mpr (by linarith)),one_mul,one_mul,
    le_sqrt (by norm_num) (by linarith)]
  linarith

end BPS.Denoise
