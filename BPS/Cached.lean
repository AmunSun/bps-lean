module

public import BPS.Oracle

/-! Algorithm 1 with a single cached gradient per anchor. A zero remaining
time means that the record is frozen and its cache will never be read. -/

public section
open Real MeasureTheory
open scoped RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    [FiniteDimensional ℝ E] (b : Blocks E D)

abbrev Cached (E D : Type*) := Record E × E × List (Query E D)

@[expose] noncomputable def initLog (T : ℝ) (z : E × E) : Cached E D :=
  ((z,T,0), if 0 < T then b.gradLog z.1 else (0,[]))

@[expose] noncomputable def nextLog (p : Cached E D) (z : Draw E) : Cached E D :=
  let ((x,v),h,n) := p.1
  let (g,l) := p.2
  if h = 0 then p else
  let s := ⟪v,g⟫
  let σ := b.β*‖v‖^2
  let r := z.1.1
  let c := Race.proposed s σ h z.1.2
  if h ≤ min r c then (((x+h • v,v),0,n),0,l) else
  let u := min r c
  let y := x+u • v
  let (m,k) := b.gradLog y
  let w := if r ≤ c then z.2.2 else
    if z.2.1 * Race.upper s σ u < max ⟪v,m⟫ 0 then Geometry.reflect m v else v
  (((y,w),h-u,n+1),m,l ++ k)

@[expose] noncomputable def loggedAt (T : ℝ) : ℕ → Tape E → Cached E D
  | 0, w => b.initLog T w.1
  | i+1, w => b.nextLog (loggedAt T i w) (w.2 i)

@[expose] def Accurate (T : ℝ) (p : Cached E D) (r : Record E) : Prop :=
  p.1 = r ∧ (r.2.1 ≠ 0 → p.2.1 = b.G r.1.1) ∧
  p.2.2.length = ((if 0 < T then 1 else 0) + r.2.2)*b.gradSize

theorem nextLog_correct {T : ℝ} {p : Cached E D} {r : Record E} (z : Draw E)
    (hp : b.Accurate T p r) : b.Accurate T (b.nextLog p z) (b.stepState r z) := by
  rcases p with ⟨⟨⟨x,v⟩,h,n⟩,g,l⟩
  rcases hp with ⟨rfl,hg,hl⟩
  change h ≠ 0 → g = b.G x at hg
  change l.length = ((if 0 < T then 1 else 0) + n)*b.gradSize at hl
  by_cases hh : h = 0
  · simp [Accurate,nextLog,stepState,hh,hl]
  have hg' := hg hh
  subst g
  let c := b.proposalTime x v h z.1.2
  by_cases ht : h ≤ min z.1.1 c
  · simp [Accurate,nextLog,stepState,select,hh,show
      h ≤ min z.1.1 (Race.proposed ⟪v,b.G x⟫ (b.β*‖v‖^2) h z.1.2) from ht,
      proposalTime,hl]
  unfold c proposalTime at ht
  by_cases hr : z.1.1 ≤ b.proposalTime x v h z.1.2
  · unfold proposalTime at hr
    rw [min_eq_left hr] at ht
    simp only [Accurate,nextLog,stepState,select,hh,ite_false,proposalTime,ht,
      hr,ite_true,min_eq_left hr,List.length_append,hl,(b.gradient_queries _).1,
      (b.gradient_queries _).2]
    simp [Nat.add_mul, Nat.add_assoc]
  · unfold proposalTime at hr
    rw [min_eq_right (le_of_not_ge hr)] at ht
    simp only [Accurate,nextLog,stepState,select,hh,ite_false,proposalTime,ht,
      hr,min_eq_right (le_of_not_ge hr),List.length_append,hl,(b.gradient_queries _).1,
      (b.gradient_queries _).2,mark,rate,signed]
    simp [Nat.add_mul, Nat.add_assoc]

theorem loggedAt_correct {T : ℝ} (ht : 0 ≤ T) (w : Tape E) (i : ℕ) :
    b.Accurate T (b.loggedAt T i w) (b.atStep T i w) := by
  induction i with
  | zero =>
    rcases ht.eq_or_lt with h|h
    · subst T
      simp [Accurate,loggedAt,atStep,initLog]
    · simp [Accurate,loggedAt,atStep,initLog,h,(b.gradient_queries _).1,(b.gradient_queries _).2]
  | succ i ih => exact b.nextLog_correct _ ih

end BPS.Blocks
