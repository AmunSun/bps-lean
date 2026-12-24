module

public import BPS.Contest
public import BPS.Stopping
public import BPS.Stream

/-! Algorithm 1 as a measurable deterministic function of fresh draws. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

abbrev Draw (E : Type*) := (ℝ × ℝ) × (ℝ × E)

@[expose] noncomputable def draws (G : Measure E) (γ : ℝ) : Measure (Draw E) :=
  ((expMeasure γ).prod (expMeasure 1)).prod (Stream.uniform.prod G)

@[expose] noncomputable def proposalTime (x v : E) (h z : ℝ) :=
  Race.proposed ⟪v,b.G x⟫ (b.β*‖v‖^2) h z

@[expose] noncomputable def mark (x v : E) (u w : ℝ) :=
  if w*Race.upper ⟪v,b.G x⟫ (b.β*‖v‖^2) u < b.rate (x+u • v,v)
    then Geometry.reflect (b.G (x+u • v)) v else v

@[expose] noncomputable def select (x v : E) (h : ℝ) (n : ℕ)
    (r c w : ℝ) (v' : E) : Record E :=
  if h ≤ min r c then ((x+h • v,v),0,n)
  else if r ≤ c then ((x+r • v,v'),h-r,n+1)
  else ((x+c • v,b.mark x v c w),h-c,n+1)

@[expose] noncomputable def stepState (p : Record E) (z : Draw E) : Record E :=
  if p.2.1 = 0 then p else
    b.select p.1.1 p.1.2 p.2.1 p.2.2 z.1.1
      (b.proposalTime p.1.1 p.1.2 p.2.1 z.1.2) z.2.1 z.2.2

theorem meas_mark : Measurable (fun z : (E × E) × (ℝ × ℝ) =>
    b.mark z.1.1 z.1.2 z.2.1 z.2.2) := by
  have hc := b.continuous_G
  unfold mark rate signed Race.upper Geometry.reflect
  apply Measurable.ite
  · apply measurableSet_lt <;> fun_prop
  all_goals fun_prop

theorem meas_select : Measurable (fun z : Record E × Draw E =>
    b.select z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2) := by
  unfold select
  apply Measurable.ite
  · apply measurableSet_le <;> fun_prop
  · fun_prop
  apply Measurable.ite
  · apply measurableSet_le <;> fun_prop
  · fun_prop
  exact ((by fun_prop : Measurable (fun z : Record E × Draw E =>
      z.1.1.1 + z.2.1.2 • z.1.1.2)).prodMk
    (b.meas_mark.comp (measurable_fst.fst.prodMk
      (measurable_snd.fst.snd.prodMk measurable_snd.snd.fst)))).prodMk (by fun_prop)

theorem meas_stepState : Measurable (fun z : Record E × Draw E => b.stepState z.1 z.2) := by
  have hc := b.continuous_G
  unfold stepState
  apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_fst
  have hm : Measurable (fun z : Record E × Draw E =>
      b.proposalTime z.1.1.1 z.1.1.2 z.1.2.1 z.2.1.2) := by
    exact Race.proposal_meas.comp (show Measurable (fun z : Record E × Draw E =>
      (⟪z.1.1.2,b.G z.1.1.1⟫,b.β*‖z.1.1.2‖^2,z.1.2.1,z.2.1.2)) by fun_prop)
  exact b.meas_select.comp (measurable_fst.prodMk
    ((measurable_snd.fst.fst.prodMk hm).prodMk measurable_snd.snd))

omit [MeasurableSpace E] [BorelSpace E] in
theorem advance (p : Record E) (z : Draw E) :
    0 ≤ (b.stepState p z).2.1 ∧
    (if p.2.1 = 0 then b.stepState p z = p else
      (b.stepState p z).2.1 = 0 ∨ (b.stepState p z).2.2 = p.2.2+1) := by
  unfold stepState select
  split_ifs with h h' hr <;> simp_all <;> grind

end BPS.Blocks
