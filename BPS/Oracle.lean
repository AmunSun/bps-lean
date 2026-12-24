module

public import BPS.Tape
public import BPS.Finite

/-! The six block operations of §2. Programs see the tuning constants and oracle
answers, never the internals of a block. A query records its actual argument.
The inverse proximal steps are fixed at L² and B−α by the block specification. -/

@[expose] public section
open Real BPS.Moreau
open scoped RealInnerProductSpace

namespace BPS

inductive Query (E D : Type*) where
  | mul (x : E)
  | adj (y : D)
  | proxF (y : D)
  | proxG (x : E)
  | valF (y : D)
  | valG (x : E)

inductive Plan (E D A : Type*) where
  | done (a : A)
  | mul (x : E) (k : D → Plan E D A)
  | adj (y : D) (k : E → Plan E D A)
  | proxF (y : D) (k : D → Plan E D A)
  | proxG (x : E) (k : E → Plan E D A)
  | valF (y : D) (k : ℝ → Plan E D A)
  | valG (x : E) (k : Option ℝ → Plan E D A)

variable {E D A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]

namespace Plan

noncomputable def gradient (o x : E) (L B α : ℝ) : Plan E D E :=
  .proxG (shifted o B α x) fun z =>
  let v := α • (x-o) + B • (x-z)
  if L = 0 then .done v else
    .mul x fun y => .proxF y fun w => .adj (L^2 • (y-w)) fun r => .done (r+v)

/-- Querying g also answers membership: none represents +∞.
The weight at an infeasible endpoint is zero. -/
noncomputable def test (o x : E) (L B α : ℝ) : Plan E D ℝ :=
  .proxG (shifted o B α x) fun z => .valG z fun gz => .valG x fun gx =>
  let residual := quad α o x + (gz.getD 0 - quad α o z + B * ‖x-z‖^2 / 2)
  let finish := fun t => .done (A := ℝ) (gx.elim 0 (fun g => exp (t + residual - g)))
  if L = 0 then finish 0 else
    .mul x fun y => .proxF y fun w => .valF w fun fw => .valF y fun fy =>
    finish (fw + L^2 * ‖y-w‖^2 / 2 - fy)

end Plan

namespace Blocks

variable (b : Blocks E D)

open Classical in
noncomputable def gValue (x : E) : Option ℝ :=
  if x ∈ b.S then some (quad b.α b.o x + b.h x) else none

open Classical in
noncomputable def accept (x : E) :=
  if x ∈ b.S then exp (b.V x - (b.base x + b.h x)) else 0

variable [CompleteSpace D] [FiniteDimensional ℝ E]

def logQuery (q : Query E D) (r : A × List (Query E D)) := (r.1, q :: r.2)

noncomputable def execute : Plan E D A → A × List (Query E D)
  | .done a => (a, [])
  | .mul x k => logQuery (.mul x) (execute (k (b.K x)))
  | .adj y k => logQuery (.adj y) (execute (k (b.K.adjoint y)))
  | .proxF y k => logQuery (.proxF y) (execute (k (b.p y)))
  | .proxG x k => logQuery (.proxG x) (execute (k (b.q x)))
  | .valF y k => logQuery (.valF y) (execute (k (b.f y)))
  | .valG x k => logQuery (.valG x) (execute (k (b.gValue x)))

noncomputable def gradLog (x : E) := b.execute (Plan.gradient b.o x b.L b.B b.α)
noncomputable def testLog (x : E) := b.execute (Plan.test b.o x b.L b.B b.α)

noncomputable def gradSize := if b.L = 0 then 1 else 4
noncomputable def testSize := if b.L = 0 then 3 else 7

theorem gradient_queries (x : E) :
    (b.gradLog x).1 = b.G x ∧ (b.gradLog x).2.length = b.gradSize := by
  by_cases h : b.L = 0
  · simp [gradLog,Plan.gradient,h,execute,logQuery,G,grad,prox,gradSize]
  · simp [gradLog,Plan.gradient,h,execute,logQuery,G,grad,prox,gradSize,add_assoc]

theorem terminal_queries (x : E) :
    (b.testLog x).1 = b.accept x ∧ (b.testLog x).2.length = b.testSize := by
  have hz : b.q (shifted b.o b.B b.α x) ∈ b.S := b.mem _
  by_cases h : b.L = 0
  · have hf : b.f (b.p (b.K x)) = b.f (b.K x) := by
      have h₁ := b.lip (b.p (b.K x)) (b.K x)
      have h₂ := b.lip (b.K x) (b.p (b.K x))
      rw [h,zero_mul] at h₁ h₂
      linarith
    by_cases hx : x ∈ b.S <;>
      simp [testLog,Plan.test,h,execute,logQuery,gValue,hz,hx,testSize,accept,
        V,base,value,prox,hf]
  · by_cases hx : x ∈ b.S <;>
      simp [testLog,Plan.test,h,execute,logQuery,gValue,hz,hx,testSize,accept,
        V,base,value,prox]
    ring

end Blocks
end BPS
