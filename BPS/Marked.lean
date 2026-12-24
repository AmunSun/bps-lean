module

public import BPS.GeneralRate

/-! The integrated marked-point-process form of E.7. A segment starts at
each anchor, including one caused by a rejection. The measure on segments
counts every visited segment, including the last, censored one. -/

@[expose] public section
open Real MeasureTheory Set
open scoped ENNReal
namespace BPS.GeneralRate

inductive EndKind where
  | refresh | bounce | reject | horizon
  deriving DecidableEq

variable {I : Type*} [MeasurableSpace I]

structure Legs (I : Type*) where
  span : I → ℝ
  speed : I → ℝ
  actual : I → ℝ → ℝ
  upper : I → ℝ → ℝ
  kind : I → EndKind

namespace Legs

variable (p : Legs I) (m : Measure I) (ρ : ℝ)

noncomputable def payment (k : EndKind) (f : ℝ → ℝ → ℝ≥0∞) (i : I) :=
  if p.kind i = k then f (p.speed i) (p.span i) else 0

noncomputable def count (k : EndKind) :=
  ∫⁻ i, p.payment k (fun _ _ => 1) i ∂m

noncomputable def occupy (f : I → ℝ → ℝ≥0∞) :=
  ∫⁻ i, ∫⁻ u in Ioc 0 (p.span i), f i u ∂volume ∂m

noncomputable def intensity (f g : ℝ → ℝ → ℝ≥0∞) (i : I) (u : ℝ) :=
  ENNReal.ofReal (p.upper i u) *
    ∫⁻ w, if w * p.upper i u < p.actual i u then f (p.speed i) u
           else g (p.speed i) u ∂Stream.uniform

/-- The marked intensity law, in weak form against tests of speed and age.
No separate compensator for either accepted or rejected proposals is an input. -/
structure Marked : Prop where
  span : ∀ i, 0 ≤ p.span i
  speed : ∀ i, 0 ≤ p.speed i
  rates : ∀ i u, u ∈ Ioc 0 (p.span i) →
    0 ≤ p.actual i u ∧ p.actual i u ≤ p.upper i u ∧
    p.upper i u - p.actual i u ≤ ρ * p.speed i ^ 2 * u
  obs : ∀ k f, Measurable (Function.uncurry f) → Measurable (p.payment k f)
  law : ∀ f g, Measurable (Function.uncurry f) → Measurable (Function.uncurry g) →
    (∫⁻ i, p.payment .bounce f i + p.payment .reject g i ∂m) = p.occupy m (p.intensity f g)

variable {p m ρ}

theorem Marked.thin (h : p.Marked m ρ) (f g : ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    (∫⁻ i, p.payment .bounce f i ∂m) + (∫⁻ i, p.payment .reject g i ∂m) =
    p.occupy m (fun i u => ENNReal.ofReal (p.actual i u) * f (p.speed i) u +
      ENNReal.ofReal (p.upper i u - p.actual i u) * g (p.speed i) u) := by
  rw [← lintegral_add_left (h.obs _ _ hf),h.law f g hf hg]
  apply lintegral_congr
  intro i
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact Race.coin (h.rates i u hu).1 (h.rates i u hu).2.1 _ _

theorem Marked.bounces (h : p.Marked m ρ) :
    p.count m .bounce = p.occupy m (fun i u => ENNReal.ofReal (p.actual i u)) := by
  have e := h.thin (fun _ _ => 1) (fun _ _ => 0) measurable_const measurable_const
  have hz : p.payment .reject (fun _ _ => 0) = fun _ => 0 := by ext; simp [payment]
  simpa only [hz,lintegral_zero,add_zero,mul_one,mul_zero,count] using e

/-- Integrate the unpaid part against the rejected intensity, and charge
the complementary part only at the end of the same segment. -/
theorem Marked.rejections (h : p.Marked m ρ) (hr : 0 ≤ ρ) :
    p.count m .reject ≤ ENNReal.ofReal (√(2*ρ/π)) *
      ∫⁻ i, ENNReal.ofReal (p.speed i * p.span i) ∂m := by
  have hc : Continuous (Reset.R ρ) :=
    continuous_iff_continuousAt.mpr fun u => (Reset.ode hr u).continuousAt
  have hf : Measurable (Function.uncurry (left ρ)) := by
    unfold Function.uncurry left
    fun_prop
  have hg : Measurable (Function.uncurry (used ρ)) := by
    unfold Function.uncurry used
    fun_prop
  have e := h.thin (fun _ _ => 0) (left ρ) measurable_const hf
  have hz : p.payment .bounce (fun _ _ => 0) = fun _ => 0 := by
    funext; simp [payment]
  simp only [hz,lintegral_zero,zero_add,mul_zero] at e
  have eq : p.payment .reject (fun _ _ => 1) =
      fun i => p.payment .reject (left ρ) i + p.payment .reject (used ρ) i := by
    funext i
    unfold payment
    split <;> simp [GeneralRate.split hr (h.speed i) (h.span i)]
  rw [count,eq,lintegral_add_left (h.obs _ _ hf),e,occupy,
    ← lintegral_add_right _ (h.obs .reject _ hg),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro i
  refine le_trans (add_le_add_right ?_ _) (segment hr (h.speed i) (h.span i)
    (fun u => p.upper i u - p.actual i u) (fun u hu => (h.rates i u hu).2.2))
  unfold payment
  split
  · exact le_rfl
  exact bot_le

/-- Total gradient count for positive or zero horizon. -/
noncomputable def gradients (p : Legs I) (m : Measure I) (T : ℝ) :=
  (if 0 < T then (1:ℝ≥0∞) else 0) + p.count m .refresh +
    p.count m .bounce + p.count m .reject

/-- (E.26) and (E.27) in occupation form. The inputs specify the clock
and speed marginals. There is no hypothesis on the mean of either kind
of proposal. The time integral of the genuine intensity is on segments. -/
theorem Marked.counts (h : p.Marked m ρ) (hr : 0 ≤ ρ) {T γ : ℝ} {V : ℝ≥0∞}
    (clock : p.count m .refresh = ENNReal.ofReal γ * ENNReal.ofReal T)
    (speed : (∫⁻ i, ENNReal.ofReal (p.speed i * p.span i) ∂m) = ENNReal.ofReal T * V) :
    let R := ENNReal.ofReal T * ENNReal.ofReal (√(2*ρ/π)) * V
    p.count m .reject ≤ R ∧
    p.gradients m T ≤ 1 + ENNReal.ofReal γ * ENNReal.ofReal T +
      p.occupy m (fun i u => ENNReal.ofReal (p.actual i u)) + R := by
  have hl := h.rejections hr
  rw [speed,← mul_assoc,mul_comm _ (ENNReal.ofReal T)] at hl
  refine ⟨hl,?_⟩
  rw [gradients,clock,h.bounces]
  exact add_le_add (add_le_add_left (add_le_add_left
    (by split <;> simp) _) _) hl

end Legs
end BPS.GeneralRate
