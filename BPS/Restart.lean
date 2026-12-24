module

public import BPS.Rejection
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A sequence of independent trial records. The outcome and cost of one record
need not be independent. Indices start at zero; the successful trial is charged. -/

public section

open MeasureTheory ProbabilityTheory Set
namespace BPS.Restart

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} {Q : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : ℕ → Ω → S} {s : Set S}

/-- The first n records all failed. -/
def reach (X : ℕ → Ω → S) (s : Set S) (n : ℕ) : Set Ω :=
  {ω | ∀ i < n, X i ω ∉ s}

theorem measurable_reach (hm : ∀ i, Measurable (X i)) (hs : MeasurableSet s) (n : ℕ) :
    MeasurableSet (reach X s n) := by
  simp only [reach, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ((hm i) hs).compl

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The reach event uses only earlier records. -/
theorem factor (hi : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, P.map (X i) = Q) (hs : MeasurableSet s) (n : ℕ)
    {f : S → ℝ} (hf : Measurable f) :
    (∫ ω in reach X s n, f (X n ω) ∂P) = P.real (reach X s n) * ∫ z, f z ∂Q := by
  let R := Finset.range n
  let T : Finset ℕ := {n}
  let B : Set (R → S) := {z | ∀ i, z i ∉ s}
  have hB : MeasurableSet B := by
    simp only [B, ofPred_forall]
    exact MeasurableSet.iInter fun i => ((measurable_pi_apply i) hs).compl
  have hR : Disjoint R T := by simp [R, T]
  have hind := hi.indepFun_finset R T hR hm
  let j : T := ⟨n, by simp [T]⟩
  have heq : (B.indicator (fun _ => (1:ℝ))) ∘ (fun ω (i : R) => X i ω) =
      (reach X s n).indicator (fun _ => (1:ℝ)) := by
    funext ω
    have hiff : (fun i : R => X i ω) ∈ B ↔ ω ∈ reach X s n := by
      simp [B, reach, R]
    rw [Function.comp_apply]
    by_cases hr : ω ∈ reach X s n
    · rw [indicator_of_mem (hiff.mpr hr), indicator_of_mem hr]
    · rw [indicator_of_notMem (mt hiff.mp hr), indicator_of_notMem hr]
  have h : IndepFun ((reach X s n).indicator (fun _ => (1:ℝ))) (f ∘ X n) P := by
    rw [← heq]
    exact hind.comp (measurable_const.indicator hB) (hf.comp (measurable_pi_apply j))
  have hx := h.integral_fun_mul_eq_mul_integral
    (measurable_const.indicator (measurable_reach hm hs n)).aestronglyMeasurable
    (hf.comp (hm n)).aestronglyMeasurable
  have hp : (fun ω => (reach X s n).indicator (fun _ => (1:ℝ)) ω * (f ∘ X n) ω) =
      (reach X s n).indicator (f ∘ X n) := by
    funext ω
    by_cases hω : ω ∈ reach X s n <;> simp [hω]
  erw [hp, integral_indicator (measurable_reach hm hs n), integral_indicator_one
    (measurable_reach hm hs n)] at hx
  rw [← hl n, integral_map (hm n).aemeasurable hf.aestronglyMeasurable]
  exact hx

theorem tail (hi : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, P.map (X i) = Q) (hs : MeasurableSet s) (n : ℕ) :
    P.real (reach X s n) = (1-Q.real s)^n := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    have h := factor hi hm hl hs n (f := sᶜ.indicator (fun _ => (1:ℝ)))
      (measurable_const.indicator hs.compl)
    have he : (reach X s n).indicator (fun ω => sᶜ.indicator (fun _ => (1:ℝ)) (X n ω)) =
        (reach X s (n+1)).indicator (fun _ => (1:ℝ)) := by
      funext ω
      have heq : ω ∈ reach X s (n+1) ↔ ω ∈ reach X s n ∧ X n ω ∉ s := by
        simp only [reach, mem_ofPred_eq, Nat.forall_lt_succ_right]
      by_cases hr : ω ∈ reach X s n <;> by_cases hx : X n ω ∈ s <;>
        simp [heq, hr, hx]
    erw [← integral_indicator (measurable_reach hm hs n), he,
      integral_indicator_one (measurable_reach hm hs (n+1)), ih, integral_indicator_one hs.compl,
      probReal_compl_eq_one_sub hs, ← pow_succ] at h
    exact h

/-- Count only rewards for trials actually reached. -/
noncomputable def total (X : ℕ → Ω → S) (s : Set S) (f : S → ℝ) (ω : Ω) :=
  ∑' n, (reach X s n).indicator (f ∘ X n) ω

theorem expected (hi : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, P.map (X i) = Q) (hs : MeasurableSet s) (hb : 0 < Q.real s)
    {f : S → ℝ} (hf : Measurable f) (hfi : Integrable f Q) (hn : ∀ z, 0 ≤ f z) :
    (∫ ω, total X s f ω ∂P) = (∫ z, f z ∂Q) / Q.real s := by
  let F := fun n => (reach X s n).indicator (f ∘ X n)
  have hint (n) : Integrable (F n) P := by
    apply Integrable.indicator _ (measurable_reach hm hs n)
    exact (integrable_map_measure hf.aestronglyMeasurable (hm n).aemeasurable).mp
      (by rw [hl n]; exact hfi)
  have hle : Q.real s ≤ 1 := (measureReal_mono (subset_univ s)).trans_eq probReal_univ
  have hsum : HasSum (fun n => ∫ ω, F n ω ∂P) ((∫ z, f z ∂Q) / Q.real s) := by
    convert Rejection.restart hb hle (∫ z, f z ∂Q) using 1
    funext n
    dsimp [F, Function.comp_def]
    rw [integral_indicator (measurable_reach hm hs n), factor hi hm hl hs n hf, tail hi hm hl hs]
  have hp (n ω) : 0 ≤ F n ω := indicator_nonneg (fun _ _ => hn _) _
  have hnorm : Summable (fun n => ∫ ω, ‖F n ω‖ ∂P) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hp _ _)]
    exact hsum.summable
  exact (hasSum_integral_of_summable_integral_norm hint hnorm).unique hsum

/-- The first success is in D (use D ⊆ s). -/
def first (X : ℕ → Ω → S) (s D : Set S) : Set Ω :=
  ⋃ n, reach X s n ∩ X n ⁻¹' D

theorem first_law (hi : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, P.map (X i) = Q) (hs : MeasurableSet s) (hb : 0 < Q.real s)
    {D : Set S} (hd : MeasurableSet D) (hds : D ⊆ s) :
    P.real (first X s D) = Q.real D / Q.real s := by
  have hmeas : MeasurableSet (first X s D) :=
    MeasurableSet.iUnion fun n => (measurable_reach hm hs n).inter (hm n hd)
  have he : total X s (D.indicator (1 : S → ℝ)) =
      (first X s D).indicator (1 : Ω → ℝ) := by
    funext ω
    unfold total
    by_cases hh : ω ∈ first X s D
    · rw [indicator_of_mem hh]
      obtain ⟨n,hn,hdn⟩ := mem_iUnion.mp hh
      change X n ω ∈ D at hdn
      rw [tsum_eq_single n, indicator_of_mem hn, Function.comp_apply, indicator_of_mem hdn]
      · rfl
      intro m hmn
      rcases lt_or_gt_of_ne hmn with hm'|hm'
      · by_cases hr : ω ∈ reach X s m
        · have hno : X m ω ∉ D := fun hd' => hn m hm' (hds hd')
          rw [indicator_of_mem hr, Function.comp_apply, indicator_of_notMem hno]
        · exact indicator_of_notMem hr _
      · exact indicator_of_notMem (show ω ∉ reach X s m from fun hr => hr n hm' (hds hdn)) _
    · rw [indicator_of_notMem hh]
      refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
      intro n
      by_cases hr : ω ∈ reach X s n
      · have hn : X n ω ∉ D := fun ht => hh (mem_iUnion.mpr ⟨n,hr,ht⟩)
        rw [indicator_of_mem hr, Function.comp_apply, indicator_of_notMem hn]
      · exact indicator_of_notMem hr _
  have hx := expected hi hm hl hs hb (f := D.indicator (1 : S → ℝ))
    (measurable_one.indicator hd) ((integrable_const (1:ℝ)).indicator hd)
    (fun z => indicator_nonneg (fun _ _ => zero_le_one) z)
  rw [he, integral_indicator_one hmeas, integral_indicator_one hd] at hx
  exact hx

theorem termination (hi : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, P.map (X i) = Q) (hs : MeasurableSet s) (hb : 0 < Q.real s) :
    P.real (first X s s) = 1 :=
  (first_law hi hm hl hs hb hs (Subset.refl s)).trans (div_self hb.ne')

end BPS.Restart
