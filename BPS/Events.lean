module

public import BPS.Run
public import Mathlib.MeasureTheory.Function.L2Space

/-! Integrability and mean of the total number of events from the one-leg law. -/

public section
open Real MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace BPS.Blocks

variable {E D S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] (b : Blocks E D)
    {Q : Measure S} {ρ G : Measure E} {γ T d : ℝ}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure G]

theorem bank_test (hd : 0 < d) (hg : 0 < γ) (hw : ∀ x, 0 ≤ b.W x)
    (hm : (∫ v, v ∂G) = 0) (hv : (∫ v, ‖v‖^2 ∂G) = d) :
    b.Test G γ (b.bank d γ) (b.freshBank d γ) := by
  have hb := b.beta_pos
  have hc := b.continuous_G
  have hc' : Continuous b.W :=
    (continuous_iff_continuousAt.mpr (fun x => (b.smooth.1 x).continuousAt)).sub continuous_const
  have hi : Integrable (fun v => ‖v‖^2) G := Integrable.of_integral_ne_zero (hv ▸ hd.ne')
  have hi' : Integrable (fun v => v) G := by
    apply (hi.add (integrable_const (1:ℝ))).mono' measurable_id.aestronglyMeasurable
    refine ae_of_all _ fun v => ?_
    change ‖v‖ ≤ ‖v‖^2 + 1
    nlinarith [sq_nonneg (‖v‖-1)]
  constructor
  · unfold score bank
    fun_prop
  · intro x v h n hh
    exact le_trans (by unfold Leg.A; positivity) (b.bank_lower hd hg hw x v hh n)
  · intro x h n
    have hn : Integrable (fun v => ⟪v,b.G x⟫) G := hi'.inner_const _
    have he : (∫ v, ⟪v,b.G x⟫ ∂G) = 0 := by
      simp_rw [real_inner_comm (b.G x) _]
      rw [integral_inner hi',hm,inner_zero_right]
    let p := Leg.A b.β d*n + γ*b.W x + Leg.C b.β d γ*h
    have hi₁ := (integrable_const p).add hn
    have hi₂ := hi.const_mul (Leg.K b.β γ)
    refine ⟨hi₁.add hi₂,?_⟩
    unfold bank freshBank
    erw [integral_add hi₁ hi₂,integral_add (integrable_const p) hn,he,
      integral_const_mul,hv,integral_const,probReal_univ,one_smul,add_zero]
  · intro x v h n
    change Continuous (fun u => b.branches γ (b.bank d γ) (b.freshBank d γ) x v h n u)
    simp only [branches,bank,freshBank,Geometry.flip,Geometry.speed,rate,signed,Race.upper]
    fun_prop

variable {b} [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure Q] in
/-- No hypothesis on the count or on the law at the terminal time. -/
theorem Run.events (r : b.Run Q ρ G γ T) (ht : 0 ≤ T) (hd : 0 < d) (hg : 0 < γ)
    (hw : ∀ x, 0 ≤ b.W x) (hi : Integrable b.W ρ)
    (hm : (∫ v, v ∂G) = 0) (hv : (∫ v, ‖v‖^2 ∂G) = d) :
    Integrable (fun s => (r.N s : ℝ)) Q ∧
    Leg.A b.β d*(∫ s, (r.N s : ℝ) ∂Q) ≤
      γ*(∫ x, b.W x ∂ρ) + Leg.C b.β d γ*T + Leg.K b.β γ*d := by
  have hb := b.beta_pos
  have ha : 0 < Leg.A b.β d := by unfold Leg.A; positivity
  have hf := b.bank_test hd hg hw hm hv
  have hj : Integrable (fun x => b.freshBank d γ x T 0) ρ := by
    simp only [freshBank,Nat.cast_zero,mul_zero,zero_add]
    exact ((hi.const_mul γ).add (integrable_const _)).add (integrable_const _)
  obtain ⟨hl,he⟩ := r.stop ht hf (fun x v _ n hu => b.leg_step hd hg x v hu n) hj
  have hn (s) : Leg.A b.β d*r.N s ≤ b.bank d γ (r.Z s).1 (r.Z s).2 0 (r.N s) :=
    le_trans (le_add_of_nonneg_right (by positivity)) (b.bank_lower hd hg hw _ _ le_rfl _)
  have hN : Integrable (fun s => (r.N s : ℝ)) Q := by
    apply (hl.div_const (Leg.A b.β d)).mono' ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp r.mn).aestronglyMeasurable
    refine ae_of_all _ fun s => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (le_div_iff₀ ha).mpr ((mul_comm _ _).le.trans (hn s))
  refine ⟨hN,?_⟩
  have h := (integral_mono (hN.const_mul (Leg.A b.β d)) hl hn).trans he
  rw [integral_const_mul] at h
  simp only [freshBank,Nat.cast_zero,mul_zero,zero_add] at h
  erw [integral_add ((hi.const_mul γ).add (integrable_const _)) (integrable_const _),
    integral_add (hi.const_mul γ) (integrable_const _),integral_const_mul] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  exact h

@[expose] noncomputable def Run.cost (r : b.Run Q ρ G γ T) (s : S) : ℝ :=
  7 + 4*((if 0 < T then 1 else 0) + (r.N s : ℝ))

omit [BorelSpace E] [IsProbabilityMeasure ρ] [IsProbabilityMeasure G] in
theorem Run.charges (r : b.Run Q ρ G γ T) (hi : Integrable (fun s => (r.N s : ℝ)) Q) :
    Measurable r.cost ∧ Integrable r.cost Q ∧ (∀ s, 0 ≤ r.cost s) ∧
    (∫ s, r.cost s ∂Q) ≤ 11*(1+∫ s, (r.N s : ℝ) ∂Q) := by
  let i : ℝ := if 0 < T then 1 else 0
  have h0 : 0 ≤ i := by unfold i; split <;> norm_num
  have h1 : i ≤ 1 := by unfold i; split <;> norm_num
  have hf := (integrable_const i).add hi
  have hn : 0 ≤ ∫ s, (r.N s : ℝ) ∂Q := integral_nonneg fun s => Nat.cast_nonneg _
  refine ⟨measurable_const.add (measurable_const.mul (measurable_const.add
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp r.mn))),
    (integrable_const _).add (hf.const_mul _),?_,?_⟩
  · intro s
    change 0 ≤ 7 + 4*(i + (r.N s : ℝ))
    positivity
  unfold cost
  erw [integral_add (integrable_const (7:ℝ)) (hf.const_mul 4),integral_const_mul,
    integral_add (integrable_const i) hi,integral_const,integral_const,
    probReal_univ,one_smul,one_smul]
  linarith only [h1,hn]

open Parity Flight

theorem event_scale {d M ε a β T₀ I N : ℝ} (hd : 1 ≤ d) (hm : 0 ≤ M)
    (he : 0 < ε) (he' : ε < 1) (ha : 0 < a) (hβ : a ≤ β)
    (ht : √(d/a)*logFactor M ε ≤ T₀) (hT : 0 ≤ T) (hT' : T ≤ T₀)
    (energy : I ≤ 2*moment d M)
    (hc : Leg.A β d*N ≤ refresh d a*I + Leg.C β d (refresh d a)*T + Leg.K β (refresh d a)*d) :
    N ≤ T₀*(11*√(β*d)) := by
  let B := √(β*d)
  have hdp : 0 < d := by linarith
  have hbp := ha.trans_le hβ
  have hb : 0 < B := by unfold B; positivity
  have hsq : B^2 = β*d := sq_sqrt (by positivity)
  have ht0 := hT.trans hT'
  have h0 : refresh d a*I ≤ 40*B^2*T₀ :=
    (contributions hd hm he he' ha hβ ht ht0 energy (J := 0) (by rw [abs_zero]; positivity)).1
  have ht1 : 2 ≤ refresh d a*T₀ := by
    have hL := log_lower hm he he'
    have hr0 := (parameters hd).1
    have hγ : 2*√a ≤ refresh d a := by
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      have h2 : 1 ≤ √(2:ℝ) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hd' : 1 ≤ √d := by rw [le_sqrt (by norm_num) hdp.le]; linarith
      unfold transport
      nlinarith
    have hT' : 1 ≤ √a*T₀ := by
      have hq : 1 ≤ √d := by rw [le_sqrt (by norm_num) hdp.le]; linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _))
      rw [← mul_assoc,← sqrt_mul ha.le,mul_div_cancel₀ _ ha.ne']
      exact one_le_mul_of_one_le_of_one_le hq hL
    linarith only [mul_le_mul_of_nonneg_right hγ ht0,hT']
  have hk : Leg.K β (refresh d a)*d ≤ 6*B^2*T₀ := by
    have hg : 0 < refresh d a := by
      have := (parameters hd).1
      unfold refresh transport
      positivity
    rw [Leg.K,div_mul_eq_mul_div,div_le_iff₀ hg,hsq]
    linarith only [mul_le_mul_of_nonneg_left ht1 (mul_nonneg hbp.le hdp.le),
      mul_nonneg hbp.le hdp.le]
  have hr : refresh d a ≤ 5*B := (endpoints hd hm he he' ha hβ ht).2.2.2
  have hc' : Leg.C β d (refresh d a)*T ≤ 171*B^2*T₀ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hT' (show 0 ≤ 171*B^2 by positivity))
    apply mul_le_mul_of_nonneg_right _ hT
    unfold Leg.C Leg.A
    change 20*B*refresh d a + 71*β*d ≤ 171*B^2
    linarith only [hsq,mul_le_mul_of_nonneg_left hr hb.le]
  apply le_of_mul_le_mul_left _ (show 0 < 20*B by positivity)
  change 20*B*N ≤ _ at hc
  change _ ≤ 20*B*(T₀*(11*B))
  linarith only [hc,hc',h0,hk,mul_nonneg (sq_nonneg B) ht0]

end BPS.Blocks
