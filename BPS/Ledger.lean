module

public import BPS.Flight

public section
open MeasureTheory
namespace BPS.Blocks
variable {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q] {T : ℝ}

/-- Charge all four block calls at initialization (when T > 0), at each
refresh and proposal. The terminal test has K, two proxes and four values.
This convention includes unused calls when an implementation short-circuits. -/
@[expose] noncomputable def queries (T : ℝ) (fresh bounce reject : S → ℕ) (s : S) : ℝ :=
  7 + 4*((if 0 < T then 1 else 0) + (fresh s : ℝ) + bounce s + reject s)

structure Ledger (Q : Measure S) (T γ trueMean badMean : ℝ) where
  fresh : S → ℕ
  bounce : S → ℕ
  reject : S → ℕ
  mf : Measurable fresh
  mb : Measurable bounce
  mr : Measurable reject
  fi : Integrable (fun s => (fresh s : ℝ)) Q
  bi : Integrable (fun s => (bounce s : ℝ)) Q
  ri : Integrable (fun s => (reject s : ℝ)) Q
  hf : (∫ s, (fresh s : ℝ) ∂Q) = γ*T
  hb : (∫ s, (bounce s : ℝ) ∂Q) = trueMean
  hr : (∫ s, (reject s : ℝ) ∂Q) = badMean

variable {γ trueMean badMean : ℝ}
@[expose] noncomputable def Ledger.cost (l : Ledger Q T γ trueMean badMean) :=
  queries T l.fresh l.bounce l.reject

theorem Ledger.calls (l : Ledger Q T γ trueMean badMean) :
    Measurable l.cost ∧ Integrable l.cost Q ∧ (∀ s, 0 ≤ l.cost s) ∧
    (∫ s, l.cost s ∂Q) ≤ 11*(1+γ*T+trueMean+badMean) := by
  let i : ℝ := if 0 < T then 1 else 0
  have h0 : 0 ≤ i := by unfold i; split <;> norm_num
  have h1 : i ≤ 1 := by unfold i; split <;> norm_num
  have h := (((integrable_const i).add l.fi).add l.bi).add l.ri
  unfold cost queries
  refine ⟨?_,(integrable_const _).add (h.const_mul _),?_,?_⟩
  · have hn : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
    exact measurable_const.add (measurable_const.mul
      (((measurable_const.add (hn.comp l.mf)).add (hn.comp l.mb)).add (hn.comp l.mr)))
  · intro s
    change 0 ≤ 7 + 4*(i + (l.fresh s : ℝ) + l.bounce s + l.reject s)
    positivity
  · have hf : 0 ≤ γ*T := l.hf ▸ integral_nonneg (fun s => Nat.cast_nonneg (l.fresh s))
    have hb : 0 ≤ trueMean := l.hb ▸ integral_nonneg (fun s => Nat.cast_nonneg (l.bounce s))
    have hr : 0 ≤ badMean := l.hr ▸ integral_nonneg (fun s => Nat.cast_nonneg (l.reject s))
    erw [integral_add (integrable_const (7:ℝ)) (h.const_mul 4),integral_const_mul,
      integral_add (((integrable_const i).add l.fi).add l.bi) l.ri,
      integral_add ((integrable_const i).add l.fi) l.bi,integral_add (integrable_const i) l.fi,
      integral_const,integral_const,probReal_univ,one_smul,one_smul,l.hf,l.hb,l.hr]
    linarith

end BPS.Blocks
