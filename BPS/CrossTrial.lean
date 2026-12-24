module

public import BPS.PropositionE7
public import BPS.CrossClock

/-! Crossing TR-BPS. The joint measure on phase and event count is constructed
from the rate at the cached anchor, with terminal rejection on fresh trials. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Denoise
open Blocks Weighted Parity
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D}
    {ν : Measure E} [IsProbabilityMeasure ν] {d ε : ℝ}
    {n : ℕ} {u : OrthonormalBasis (Fin (n+1)) ℝ E}
    {v : OrthonormalBasis (Fin n) ℝ D}

noncomputable def Path.gate (p : Path b u v) : b.Gate 4 where
  upper t z := crossing u b.B (b.signed z) z t
  regular := by
    have := b.continuous_G
    apply Continuous.measurable
    unfold Function.uncurry crossing wallFlight wall signed
    fun_prop
  along z s t := by
    apply Continuous.intervalIntegrable
    unfold crossing wallFlight wall
    fun_prop
  dominates z _ ht := (p.cross_bound z ht).1
  slack z _ ht := (p.cross_bound z ht).2

noncomputable def Path.draw (p : Path b u v) (ν : Measure E) (d ε : ℝ) :=
  p.gate.trial (ν.prod (stdGaussian E)) (Flight.refresh d 1) (horizon5 d ε)

noncomputable def calls (b : Blocks E D) (T : ℝ) (p : Phase E × ℕ) : ℝ :=
  ((if 0 < T then 1 else 0) + (p.2:ℝ))*b.gradSize + b.testSize


omit [CompleteSpace D] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem calls_bound (b : Blocks E D) (Q : Measure (Phase E × ℕ)) [IsProbabilityMeasure Q]
    {T A : ℝ} (hA : 0 ≤ A) (h : (∫⁻ p, (p.2:ℝ≥0∞) ∂Q) ≤ ENNReal.ofReal A) :
    Measurable (calls b T) ∧ Integrable (calls b T) Q ∧ (∀ z, 0 ≤ calls b T z) ∧
    (∫ z, calls b T z ∂Q) ≤ 7+4*(1+A) := by
  let N := fun z : Phase E × ℕ => (z.2:ℝ)
  have hm : Measurable N := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp measurable_snd
  have hn : 0 ≤ᵐ[Q] N := ae_of_all _ fun _ => Nat.cast_nonneg _
  have hl : (∫⁻ z, ENNReal.ofReal (N z) ∂Q) ≤ ENNReal.ofReal A := by simpa [N] using h
  have hi : Integrable N Q :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,ENNReal.ofReal_le_ofReal_iff hA] at hl
  have hc : Measurable (calls b T) :=
    ((measurable_const.add hm).mul measurable_const).add measurable_const
  have hi' : Integrable (calls b T) Q :=
    (((integrable_const _).add hi).mul_const _).add (integrable_const _)
  have hp (z) : 0 ≤ calls b T z ∧ calls b T z ≤ 7+4*(1+N z) := by
    have hx : 0 ≤ (z.2:ℝ) := Nat.cast_nonneg _
    by_cases hT : 0 < T <;> by_cases hL : b.L = 0 <;>
      simp [calls,N,gradSize,testSize,hL,hT] <;> constructor <;> linarith
  refine ⟨hc,hi',fun z => (hp z).1,?_⟩
  have hj : Integrable (fun z => 7+4*(1+N z)) Q :=
    (integrable_const _).add (((integrable_const _).add hi).const_mul _)
  refine (integral_mono hi' hj (fun z => (hp z).2)).trans ?_
  have hk : Integrable (fun z => 4*(1+N z)) Q := ((integrable_const _).add hi).const_mul _
  rw [integral_add (integrable_const _) hk,
    integral_const_mul,integral_add (integrable_const _) hi]
  simp only [integral_const,probReal_univ,one_smul]
  linarith

end BPS.Denoise
