module

public import BPS.Structured

/-! Corollary 5.2: the clock is evaluated from the cached signed
derivative and the coordinates, with no gradient between anchors. -/

@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Denoise
open Blocks Moreau
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    {n : ℕ} {b : Blocks E D} {u : OrthonormalBasis (Fin (n+1)) ℝ E}
    {v : OrthonormalBasis (Fin n) ℝ D}

noncomputable def wallFlight (u : OrthonormalBasis (Fin (n+1)) ℝ E)
    (k : ℝ) (z : Phase E) :=
  wall k (fun i => ⟪u i,z.1⟫) (fun i => ⟪u i,z.2⟫)

noncomputable def crossing (u : OrthonormalBasis (Fin (n+1)) ℝ E)
    (k s : ℝ) (z : Phase E) (t : ℝ) :=
  max (s + 5*‖z.2‖^2*t + (wallFlight u k z t - wallFlight u k z 0)) 0

omit [CompleteSpace D] [FiniteDimensional ℝ E] in
/-- Orthant projection from the minimizer's variational inequality. -/
theorem Path.wall_coord (p : Path b u v) (x : E) (i : Fin (n+1)) :
    ⟪u i,grad b.prox b.B x⟫ = b.B * min ⟪u i,x⟫ 0 := by
  by_cases hx : 0 ≤ ⟪u i,x⟫
  · rw [min_eq_right hx,mul_zero,real_inner_comm]
    exact wall_flat u p.orthant p.zero x i hx
  let t := ⟪u i,b.prox x⟫
  have hp := b.residual.mem x
  have ht : 0 ≤ t := (p.orthant _).mp hp i
  have hz : b.prox x + (-t) • u i ∈ b.S := by
    rw [p.orthant]
    intro j
    rw [inner_add_right,real_inner_smul_right]
    by_cases he : j = i
    · subst j
      simp [u.orthonormal.norm_eq_one,t]
    rw [u.orthonormal.2 he,mul_zero,add_zero]
    exact (p.orthant _).mp hp j
  have h := b.residual.support x hz
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_comm,grad,real_inner_smul_right,
    inner_sub_right,p.zero _ hz,p.zero _ hp] at h
  have ht0 : t = 0 := by
    by_contra ha
    exact (not_lt_of_ge h) (by
      rw [sub_self]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (lt_of_le_of_ne ht (Ne.symm ha)))
        (mul_neg_of_pos_of_neg b.pos (sub_neg.mpr ((not_le.mp hx).trans_le ht))))
  rw [grad,real_inner_smul_right,inner_sub_right,min_eq_left (not_le.mp hx).le]
  change b.B*(⟪u i,x⟫-t) = _
  rw [ht0,sub_zero]

omit [CompleteSpace D] [FiniteDimensional ℝ E] in
theorem Path.wall_eq (p : Path b u v) (z : Phase E) (t : ℝ) :
    ⟪z.2,grad b.prox b.B (fly t z).1⟫ = wallFlight u b.B z t := by
  rw [← u.sum_inner_mul_inner,wallFlight,wall,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [p.wall_coord,real_inner_comm (u i) z.2]
  simp only [fly,inner_add_right,real_inner_smul_right]
  ring

theorem Path.cross_bound (p : Path b u v) (z : Phase E) {t : ℝ} (ht : 0 ≤ t) :
    b.rate (fly t z) ≤ crossing u b.B (b.signed z) z t ∧
    crossing u b.B (b.signed z) z t - b.rate (fly t z) ≤ 4*‖z.2‖^2*t := by
  let x := z.1
  let y := x + t • z.2
  let g := fun x => b.K.adjoint (grad b.p (b.L^2) (b.K x))
  have hy : y-x = t • z.2 := add_sub_cancel_left _ _
  have hg := b.first.model.pull (sq_nonneg _) b.K
  have ha := hg x y
  have hb := hg y x
  rw [← neg_sub y x] at hb
  simp only [hy,inner_neg_right,real_inner_smul_right,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht] at ha hb
  let r := ⟪z.2,g y⟫ - ⟪z.2,g x⟫
  have hr : 0 ≤ r ∧ r ≤ 4*‖z.2‖^2*t := by
    rcases ht.eq_or_lt with h|h
    · simp [r,y,← h]
    unfold r g
    rw [real_inner_comm _ z.2,real_inner_comm _ z.2]
    have h4 : b.L^2*‖b.K‖^2 ≤ 4 := by linarith [p.scales.1,p.alpha]
    constructor
    · apply le_of_mul_le_mul_left _ h
      linarith only [ha.1,hb.1]
    apply le_of_mul_le_mul_left _ h
    linarith only [ha.2,hb.2,mul_le_mul_of_nonneg_right h4 (sq_nonneg (t*‖z.2‖))]
  have he : b.signed (fly t z) = b.signed z + (wallFlight u b.B z t - wallFlight u b.B z 0)
      + ‖z.2‖^2*t + r := by
    rw [← p.wall_eq,← p.wall_eq]
    simp only [signed,G,fly,p.alpha,one_smul,inner_add_right,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,zero_smul,add_zero,r,g,x,y]
    ring
  have hw := (Cost.wall (fun i => ⟪u i,z.1⟫) (fun i => ⟪u i,z.2⟫) ht b.pos.le).2
  have hq : (∑ i, ⟪u i,z.2⟫^2) = ‖z.2‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using u.sum_sq_norm_inner_right z.2
  rw [hq] at hw
  have hm := Cost.path (s := b.signed z) (t := b.signed (fly t z))
    (z := wallFlight u b.B z t - wallFlight u b.B z 0) hw
    (by linarith only [he,hr.1]) (by linarith only [he,hr.2])
  exact ⟨hm.1,hm.2.2⟩

end BPS.Denoise
