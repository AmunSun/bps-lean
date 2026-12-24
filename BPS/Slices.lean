module

public import BPS.Blocks

/-! Ellipsoidal dilation in density coordinates, including hard constraints. -/

public section
open Set Real Filter MeasureTheory
open scoped Topology
open BPS.Moreau
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] (b : Blocks E D)

@[expose] noncomputable def raw (x z : E) :=
  exp (-(b.f (b.K x) + quad b.α b.o x + b.h z))

/-- Vertical displacement is δ times w. Zero accounts for an empty slice. -/
@[expose] def levels (δ : ℝ) (x : E) (t : ℝ) : Set ℝ := {a | a = 0 ∨
  ∃ z ∈ b.S, ∃ w : ℝ, 0 ≤ w ∧ ‖x-z‖^2+w^2 ≤ (b.scale*t)^2 ∧
    a = exp (δ*w) * b.raw x z}

@[expose] noncomputable def slice (δ : ℝ) (x : E) (t : ℝ) := sSup (b.levels δ x t)
@[expose] noncomputable def A := b.slice 0

theorem bounded {δ t : ℝ} (hd : 0 ≤ δ) (ht : 0 ≤ t) (x : E) :
    BddAbove (b.levels δ x t) := by
  have hs := b.scales.1
  refine ⟨exp (δ*(b.scale*t) -(b.f (b.K x)+quad b.α b.o x+
    value b.h b.prox b.B x) + b.B*(b.scale*t)^2/2),?_⟩
  rintro a (rfl|⟨z,hz,w,hw,hc,rfl⟩)
  · exact (exp_pos _).le
  rw [raw,← exp_add,exp_le_exp]
  have h1 : w ≤ b.scale*t := le_of_sq_le_sq (by nlinarith) (by positivity)
  have h2 : value b.h b.prox b.B x ≤ b.h z + b.B*‖x-z‖^2/2 := b.residual.best x hz
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hd,
    mul_le_mul_of_nonneg_left (show ‖x-z‖^2 ≤ (b.scale*t)^2 by nlinarith) b.pos.le]

theorem nonneg (x : E) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ b.A x t :=
  le_csSup (b.bounded le_rfl ht x) (Or.inl rfl)

theorem grows (x : E) : MonotoneOn (b.A x) (Ici 0) := by
  intro s hs t ht hst
  apply csSup_le (show (b.levels 0 x s).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro a (rfl|⟨z,hz,w,hw,hc,rfl⟩)
  · exact b.nonneg x t ht
  apply le_csSup (b.bounded le_rfl ht x)
  exact Or.inr ⟨z,hz,w,hw,hc.trans (pow_le_pow_left₀ (mul_nonneg b.scales.1.le hs)
    (mul_le_mul_of_nonneg_left hst b.scales.1.le) 2),rfl⟩

theorem feasible {z : E} (hz : z ∈ b.S) (x : E) {t : ℝ} (ht : 0 ≤ t)
    (hc : ‖x-z‖ ≤ b.scale*t) : b.raw x z ≤ b.A x t := by
  apply le_csSup (b.bounded le_rfl ht x)
  exact Or.inr ⟨z,hz,0,le_rfl,by simpa using pow_le_pow_left₀ (norm_nonneg _) hc 2,by simp⟩

theorem sandwich {δ t : ℝ} (hd : 0 ≤ δ) (ht : 0 ≤ t) (x : E) :
    b.A x t ≤ b.slice δ x t ∧
    b.slice δ x t ≤ exp (δ*b.scale*t)*b.A x t := by
  have hs := b.scales.1
  constructor
  · apply csSup_le (show (b.levels 0 x t).Nonempty from ⟨0,Or.inl rfl⟩)
    intro a ha
    apply le_csSup (b.bounded hd ht x)
    rcases ha with h|⟨z,hz,w,hw,hc,rfl⟩
    · exact Or.inl h
    exact Or.inr ⟨z,hz,0,le_rfl,by nlinarith,by simp⟩
  · apply csSup_le (show (b.levels δ x t).Nonempty from ⟨0,Or.inl rfl⟩)
    rintro a (rfl|⟨z,hz,w,hw,hc,rfl⟩)
    · exact mul_nonneg (exp_pos _).le (b.nonneg x t ht)
    apply mul_le_mul _ (b.feasible hz x ht (le_of_sq_le_sq (by nlinarith) (by positivity)))
      (exp_pos _).le (exp_pos _).le
    rw [exp_le_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (by nlinarith) (by positivity)) hd

open Classical in
theorem target (x : E) : b.A x 0 = if x ∈ b.S then b.raw x x else 0 := by
  apply le_antisymm
  · apply csSup_le (show (b.levels 0 x 0).Nonempty from ⟨0,Or.inl rfl⟩)
    rintro a (rfl|⟨z,hz,w,hw,hc,rfl⟩)
    · split
      · exact (exp_pos _).le
      · exact le_rfl
    have he : x = z := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-z)]))
    subst z
    simp [hz]
  · split
    next hx => exact b.feasible hx x le_rfl (by simp)
    exact b.nonneg x 0 le_rfl

theorem dominates (x : E) : b.A x 0 ≤ b.U x := by
  rw [b.target]
  split
  next hx =>
    have hi : value b.h b.prox b.B x ≤ b.h x + b.B*‖x-x‖^2/2 := b.residual.best x hx
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,zero_div,add_zero] at hi
    rw [U,V,raw,exp_le_exp]
    linarith only [hi,(b.gap (b.K x)).1]
  exact (exp_pos _).le

theorem witness (x : E) : ∃ c, 0 ≤ c ∧
    b.U x ≤ exp (1/2) * (Shell.gauss c * b.A x c) := by
  let c := √b.B * ‖x-b.prox x‖
  have hp := b.pos
  have hc : 0 ≤ c := by unfold c; positivity
  have he : b.scale*c = ‖x-b.prox x‖ := inv_mul_cancel_left₀ (sqrt_pos.mpr hp).ne' _
  have hs : c^2 = b.B * ‖x-b.prox x‖^2 := by unfold c; rw [mul_pow,sq_sqrt hp.le]
  refine ⟨c,hc,le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (b.feasible (b.residual.mem x) x hc he.ge) (exp_pos _).le) (exp_pos _).le)⟩
  change exp (-b.V x) ≤ exp (1/2)*(exp (-(1/2)*c^2) * b.raw x (b.prox x))
  rw [raw,← exp_add,← exp_add,exp_le_exp,hs,V]
  have ht := (b.gap (b.K x)).2
  unfold value at *
  linarith only [ht]

variable [MeasurableSpace E] (m : Measure E)
@[expose] noncomputable def mass (δ t : ℝ) := ∫ x, b.slice δ x t ∂m

theorem mass_zero {δ : ℝ} (hd : 0 ≤ δ) : b.mass m δ 0 = b.mass m 0 0 := by
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  exact le_antisymm (by simpa [A] using (b.sandwich hd le_rfl x).2)
    (b.sandwich hd le_rfl x).1

end BPS.Blocks
