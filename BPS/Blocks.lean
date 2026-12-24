module

public import BPS.Moreau
public import BPS.Variation

/-! The two block oracles and the actual potential in the reading edition.
Functions on an effective domain are evaluated only on that domain. -/

public section
open Set Real Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open BPS.Moreau
namespace BPS

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-- A query to g uses inverse step B - α at the shifted argument. -/
@[expose] noncomputable def shifted (o : E) (B α : ℝ) (x : E) :=
  o + (B / (B-α)) • (x-o)

structure Blocks (E D : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] where
  K : E →L[ℝ] D
  f : D → ℝ
  h : E → ℝ
  S : Set E
  o : E
  L : ℝ
  α : ℝ
  P : ℝ
  p : D → D
  q : E → E
  lip : ∀ x y, f x - f y ≤ L*‖x-y‖
  first : Block univ f p (L^2)
  convex : ConvexOn ℝ S h
  ha : 0 ≤ α
  hp : 0 < P
  mem : ∀ x, q x ∈ S
  best : let B := max (4*P^2) (2*α)
         ∀ y, IsMinOn (fun z => h z + quad α o z + (B-α)*‖y-z‖^2/2) S (q y)

namespace Blocks
variable (b : Blocks E D)

@[expose] noncomputable def B := max (4*b.P^2) (2*b.α)
@[expose] noncomputable def β := b.L^2*‖b.K‖^2 + 4*b.P^2 + 3*b.α
@[expose] noncomputable def scale := (√b.B)⁻¹
@[expose] noncomputable def prox (x : E) := b.q (shifted b.o b.B b.α x)
@[expose] noncomputable def V (x : E) :=
  value b.f b.p (b.L^2) (b.K x) + quad b.α b.o x + value b.h b.prox b.B x
@[expose] noncomputable def U (x : E) := exp (-b.V x)
@[expose] noncomputable def G [CompleteSpace E] [CompleteSpace D] (x : E) :=
  b.K.adjoint (grad b.p (b.L^2) (b.K x)) + b.α • (x-b.o) + grad b.prox b.B x

theorem pos : 0 < b.B := by
  have := b.hp
  exact lt_of_lt_of_le (by positivity : 0 < 4*b.P^2) (le_max_left _ _)

theorem scales : 0 < b.scale ∧ b.scale*b.P ≤ 1/2 ∧ b.B/2 ≤ b.B-b.α ∧
    b.L^2*‖b.K‖^2 + b.α + b.B ≤ b.β := by
  have h := b.pos
  have ha := b.ha
  have hp := b.hp
  have hl : 4*b.P^2 ≤ b.B := le_max_left _ _
  have hr : 2*b.α ≤ b.B := le_max_right _ _
  refine ⟨inv_pos.mpr (sqrt_pos.mpr h),?_,by linarith,?_⟩
  · rw [scale,inv_mul_le_iff₀ (sqrt_pos.mpr h)]
    nlinarith [sq_sqrt h.le,sqrt_nonneg b.B]
  · unfold β
    have hu : b.B ≤ 4*b.P^2 + 2*b.α := max_le (by linarith) (by nlinarith)
    linarith

theorem beta_pos : 0 < b.β := by
  have := b.hp
  have := b.ha
  unfold β
  positivity

theorem complete (x z : E) :
    quad b.α b.o z + (b.B-b.α)*‖shifted b.o b.B b.α x-z‖^2/2 =
    b.B*‖x-z‖^2/2 + b.α*b.B*‖x-b.o‖^2/(2*(b.B-b.α)) := by
  have hp := b.pos
  have hn : 0 < b.B-b.α := by linarith [b.scales.2.2.1]
  unfold quad shifted
  rw [show b.o+(b.B/(b.B-b.α)) • (x-b.o)-z = (b.B/(b.B-b.α)) • (x-b.o)-(z-b.o) by abel,
    show x-z = x-b.o-(z-b.o) by abel,norm_sub_sq_real (_ • _),
    norm_sub_sq_real (x-b.o),real_inner_smul_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos hp hn)]
  field_simp
  ring

theorem residual : Block b.S b.h b.prox b.B := by
  refine ⟨b.convex,b.pos.le,fun x => b.mem _,fun x => ?_⟩
  intro z hz
  have hi := b.best (shifted b.o b.B b.α x) hz
  change b.h (b.prox x) + quad b.α b.o (b.prox x) +
    (b.B-b.α)*‖shifted b.o b.B b.α x-b.prox x‖^2/2 ≤
    b.h z + quad b.α b.o z + (b.B-b.α)*‖shifted b.o b.B b.α x-z‖^2/2 at hi
  change b.h (b.prox x) + b.B*‖x-b.prox x‖^2/2 ≤ b.h z + b.B*‖x-z‖^2/2
  linarith only [hi,b.complete x (b.prox x),b.complete x z]

theorem gap (x : D) : 0 ≤ b.f x - value b.f b.p (b.L^2) x ∧
    b.f x - value b.f b.p (b.L^2) x ≤ 1/2 := by
  have hi := b.first.best x (mem_univ x)
  change value b.f b.p (b.L^2) x ≤ b.f x + b.L^2 * ‖x-x‖^2/2 at hi
  refine ⟨sub_nonneg.mpr (by simpa using hi),?_⟩
  unfold value
  linarith only [sq_nonneg (b.L*‖x-b.p x‖ - 1),b.lip x (b.p x)]

variable [CompleteSpace E] [CompleteSpace D]

theorem model (c : ℝ) : Model (fun x => b.V x - c) b.G b.β :=
  (b.first.model.pull (sq_nonneg _) b.K).combine b.o c b.residual.model b.ha b.scales.2.2.2

theorem smooth : (∀ x, HasGradientAt b.V (b.G x) x) ∧
    ∀ x y, ‖b.G x - b.G y‖ ≤ b.β * ‖x-y‖ := by
  have h : Model b.V b.G b.β := by simpa using b.model 0
  exact ⟨h.gradient, h.lipschitz b.beta_pos⟩

theorem measurable [MeasurableSpace E] [BorelSpace E] : Measurable b.U :=
  (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr
    (fun x => (b.smooth.1 x).continuousAt)).neg).measurable

end Blocks
end BPS
