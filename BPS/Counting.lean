module

public import BPS.Ledger
public import BPS.Reset
public import BPS.BlockMoments

/-! The two counting estimates from the compensator identities, with the
signed derivative and the delayed positive-part envelope of Algorithm 1. -/

public section
open Real Set MeasureTheory
open scoped RealInnerProductSpace
open BPS.Flight
namespace BPS.Blocks

variable {E D S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    (b : Blocks E D)

theorem increment (x v : E) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ⟪v,b.G (x+t • v)⟫ - ⟪v,b.G x⟫ ∧
    ⟪v,b.G (x+t • v)⟫ - ⟪v,b.G x⟫ ≤ b.β*‖v‖^2*t := by
  have h := b.model 0
  have hi := (h x (x+t • v)).1
  have hj := (h (x+t • v) x).1
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_comm] at hi
  rw [show x - (x+t • v) = -(t • v) by abel,inner_neg_right,
    real_inner_smul_right,real_inner_comm] at hj
  constructor
  · rcases ht.eq_or_lt with he|he
    · simp [← he]
    apply le_of_mul_le_mul_left _ he
    linarith only [hi,hj]
  · rw [← inner_sub_right]
    refine (real_inner_le_norm _ _).trans ?_
    have hh := b.smooth.2 (x+t • v) x
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg v)]

@[expose] noncomputable def rate (z : E × E) := max (b.signed z) 0
@[expose] noncomputable def excess (z : E × E) (u : ℝ) :=
  max (⟪z.2,b.G (z.1 - u • z.2)⟫+b.β*‖z.2‖^2*u) 0 - b.rate z

theorem envelope (z : E × E) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ b.excess z u ∧ b.excess z u ≤ b.β*‖z.2‖^2*u := by
  have hi := b.increment (z.1-u • z.2) z.2 hu
  rw [sub_add_cancel] at hi
  unfold excess rate signed
  apply Envelope.residual_excess <;> linarith [hi.1,hi.2]

theorem jump (x v : E) :
    (b.signed (x,Geometry.reflect (b.G x) v)-b.signed (x,v))*b.rate (x,v) =
      -2*b.rate (x,v)^2 := by
  simp only [rate,signed,Geometry.flip]
  rcases le_total ⟪v,b.G x⟫ 0 with h|h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

variable [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]

theorem mean_sq {f : S → ℝ} (h : Integrable f Q) (h2 : Integrable (fun s => f s^2) Q) :
    (∫ s, f s ∂Q)^2 ≤ ∫ s, f s^2 ∂Q := by
  let c := ∫ s, f s ∂Q
  have hi : 0 ≤ ∫ s, f s^2 - 2*c*f s + c^2 ∂Q := by
    apply integral_nonneg
    intro s
    change 0 ≤ f s^2 - 2*c*f s + c^2
    linarith only [sq_nonneg (f s-c)]
  erw [integral_add (h2.sub (h.const_mul (2*c))) (integrable_const (c^2)),
    integral_sub h2 (h.const_mul _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at hi
  unfold c at hi
  linarith only [hi]

@[expose] noncomputable def correction (z : E × E) (u : ℝ) := Reset.R (b.β*‖z.2‖^2) u
@[expose] noncomputable def drift (γ : ℝ) (z : E × E) (u : ℝ) :=
  Reset.drift (b.β*‖z.2‖^2) u (b.excess z u) (b.rate z) γ

theorem mean_drift {γ d : ℝ} (hg : 0 ≤ γ) {Z : S → E × E} {u : S → ℝ}
    (hu : ∀ᵐ s ∂Q, 0 ≤ u s) (hv : Integrable (fun s => ‖(Z s).2‖) Q)
    (hv2 : Integrable (fun s => ‖(Z s).2‖^2) Q) (hd : (∫ s, ‖(Z s).2‖^2 ∂Q) = d)
    (hi : Integrable (fun s => b.drift γ (Z s) (u s)) Q) :
    (∫ s, b.drift γ (Z s) (u s) ∂Q) ≤ √(2*b.β/π)*√d := by
  have hh := mean_sq hv hv2
  rw [hd] at hh
  have hm := le_sqrt_of_sq_le hh
  refine le_trans (integral_mono_ae hi (hv.const_mul (√(2*b.β/π))) ?_) ?_
  · filter_upwards [hu] with s hs
    exact Reset.drift_bound b.beta_pos.le (norm_nonneg _) hs (b.envelope _ hs).2
      (le_max_right _ _) hg
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm (sqrt_nonneg _)

/-- A finite flight segment, with its starting position and velocity. -/
structure Segment (E : Type*) where
  x : E
  v : E
  t : ℝ
  nonneg : 0 ≤ t

@[expose] noncomputable def slopeChange (p : Segment E) :=
  ⟪p.v,b.G (p.x+p.t • p.v)⟫ - ⟪p.v,b.G p.x⟫

@[expose] noncomputable def kinetic (p : Segment E) := ‖p.v‖^2*p.t

theorem segments (l : List (Segment E)) :
    (l.map b.slopeChange).sum ≤ b.β * (l.map kinetic).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    apply add_le_add _ ih
    rw [kinetic,← mul_assoc]
    exact (b.increment p.x p.v p.nonneg).2

omit [IsProbabilityMeasure Q] in
theorem continuous_motion (pieces : S → List (Segment E))
    (hi : Integrable (fun s => ((pieces s).map b.slopeChange).sum) Q)
    (hj : Integrable (fun s => ((pieces s).map kinetic).sum) Q)
    {d T : ℝ} (he : (∫ s, ((pieces s).map kinetic).sum ∂Q) = d*T) :
    (∫ s, ((pieces s).map b.slopeChange).sum ∂Q) ≤ b.β*d*T := by
  have h := integral_mono hi (hj.const_mul b.β) (fun s => b.segments (pieces s))
  rw [integral_const_mul,he,← mul_assoc] at h
  exact h

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem kinetic_average {T d : ℝ} (ht : 0 ≤ T) (hd : 1 ≤ d)
    (pieces : S → List (Segment E)) (Z : ℝ → S → E × E)
    (hm : Measurable (fun p : ℝ × S => ‖(Z p.1 p.2).2‖^2))
    (hv : ∀ t ∈ Ioc 0 T, (∫ s, ‖(Z t s).2‖^2 ∂Q) = d)
    (hs : ∀ᵐ s ∂Q, ((pieces s).map kinetic).sum = ∫ t in Ioc 0 T, ‖(Z t s).2‖^2) :
    Integrable (fun s => ((pieces s).map kinetic).sum) Q ∧
    (∫ s, ((pieces s).map kinetic).sum ∂Q) = d*T := by
  let F := fun (t : ℝ) s => ‖(Z t s).2‖^2
  let m := volume.restrict (Ioc 0 T)
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (by simp)
  have hl : (fun t => ∫ s, F t s ∂Q) =ᵐ[m] fun _ => d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact hv t ht'
  have h : Integrable (Function.uncurry F) (m.prod Q) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
      apply Integrable.of_integral_ne_zero
      rw [hv t ht']
      linarith
    · simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_ : ℝ))]
      exact (integrable_const d).congr hl.symm
  change (fun s => ((pieces s).map kinetic).sum) =ᵐ[Q] (fun s => ∫ t, F t s ∂m) at hs
  refine ⟨h.integral_prod_right.congr hs.symm,?_⟩
  rw [integral_congr_ae hs,← integral_integral_swap h,integral_congr_ae hl]
  unfold m
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht,sub_zero,mul_comm]

/-- Compensation identities at the actual and covering horizons. The sum of slope changes is the
mean change of the signed derivative due to continuous motion, without jumps.
The two jump contributions are kept separate. -/
structure Counts (Q : Measure S) (d a T T₀ : ℝ) where
  Z : ℝ → S → E × E
  age : ℝ → S → ℝ
  pieces : S → List (Segment E)
  rejected : ℝ
  age_nonneg : ∀ t, 0 ≤ t → ∀ᵐ s ∂Q, 0 ≤ age t s
  first : IntegrableOn (fun t => ∫ s, b.rate (Z t s) ∂Q) (Ioc 0 T₀)
  second : IntegrableOn (fun t => ∫ s, b.rate (Z t s)^2 ∂Q) (Ioc 0 T₀)
  rate_int : ∀ t ∈ Ioc 0 T₀, Integrable (fun s => b.rate (Z t s)) Q
  square_int : ∀ t ∈ Ioc 0 T₀, Integrable (fun s => b.rate (Z t s)^2) Q
  speed_int : ∀ t ∈ Ioc 0 T, Integrable (fun s => ‖(Z t s).2‖) Q
  speed_sq : ∀ t ∈ Ioc 0 T₀, (∫ s, ‖(Z t s).2‖^2 ∂Q) = d
  drift_int : ∀ t ∈ Ioc 0 T, Integrable
    (fun s => b.drift (refresh d a) (Z t s) (age t s)) Q
  drift_time : IntegrableOn
    (fun t => ∫ s, b.drift (refresh d a) (Z t s) (age t s) ∂Q) (Ioc 0 T)
  reset_balance : rejected + (∫ s, b.correction (Z T s) (age T s) ∂Q) =
    ∫ t in Ioc 0 T, ∫ s, b.drift (refresh d a) (Z t s) (age t s) ∂Q
  motion_int : Integrable (fun s => ((pieces s).map b.slopeChange).sum) Q
  kinetic_meas : Measurable (fun p : ℝ × S => ‖(Z p.1 p.2).2‖^2)
  kinetic_path : ∀ᵐ s ∂Q, ((pieces s).map kinetic).sum = ∫ t in Ioc 0 T₀, ‖(Z t s).2‖^2
  bounce_balance : (∫ s, b.signed (Z T₀ s) ∂Q) = (∫ s, ((pieces s).map b.slopeChange).sum ∂Q) + (∫ t in Ioc 0 T₀, ∫ s,
    (b.signed ((Z t s).1,Geometry.reflect (b.G (Z t s).1) (Z t s).2) -
      b.signed (Z t s))*b.rate (Z t s) ∂Q) + refresh d a*((∫ s, b.W (Z 0 s).1 ∂Q)-
        (∫ s, b.W (Z T₀ s).1 ∂Q))
  ledger : Ledger Q T (refresh d a) (∫ t in Ioc 0 T, ∫ s, b.rate (Z t s) ∂Q) rejected

variable {b} {d a T T₀ : ℝ}

theorem Counts.rejections (h : b.Counts Q d a T T₀)
    (hd : 1 ≤ d) (hg : 0 ≤ refresh d a) (ht : 0 ≤ T) (hle : T ≤ T₀) :
    h.rejected ≤ T * √(2*b.β/π) * √d := by
  have hc : 0 ≤ ∫ s, b.correction (h.Z T s) (h.age T s) ∂Q := by
    apply integral_nonneg_of_ae
    filter_upwards [h.age_nonneg T ht] with s hs
    exact (Reset.bound (mul_nonneg b.beta_pos.le (sq_nonneg _)) hs).1
  have hi : IntegrableOn (fun _ : ℝ => √(2*b.β/π)*√d) (Ioc 0 T) :=
    integrableOn_const (by simp)
  have hu := setIntegral_mono_on h.drift_time hi measurableSet_Ioc (fun t h' =>
    b.mean_drift hg (h.age_nonneg _ h'.1.le) (h.speed_int t h')
      (Integrable.of_integral_ne_zero (by rw [h.speed_sq t ⟨h'.1,h'.2.trans hle⟩]; linarith))
      (h.speed_sq t ⟨h'.1,h'.2.trans hle⟩) (h.drift_int t h'))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht,sub_zero] at hu
  linarith only [hu,hc,h.reset_balance]

@[expose] noncomputable def Counts.inputs (h : b.Counts Q d a T T₀)
    (hd : 1 ≤ d) (hg : 0 ≤ refresh d a) (ht : 0 ≤ T) (hle : T ≤ T₀) (hw : ∀ x, 0 ≤ b.W x) :
    Flight.Inputs d a b.β T T₀ 11 (∫ s, h.ledger.cost s ∂Q) where
  q t := ∫ s, b.rate (h.Z t s) ∂Q
  q₂ t := ∫ s, b.rate (h.Z t s)^2 ∂Q
  initial := ∫ s, b.W (h.Z 0 s).1 ∂Q
  terminal := ∫ s, b.signed (h.Z T₀ s) ∂Q
  rejected := h.rejected
  ρ := b.β
  speed := √d
  first := h.first
  second := h.second
  nonneg _ _ := integral_nonneg fun _ => le_max_right _ _
  jensen t ht' := mean_sq (h.rate_int t ht') (h.square_int t ht')
  compensation := by
    obtain ⟨ki,km⟩ := kinetic_average (ht.trans hle) hd h.pieces h.Z h.kinetic_meas h.speed_sq h.kinetic_path
    have hh := h.bounce_balance
    simp only [b.jump,integral_const_mul] at hh
    linarith only [hh,b.continuous_motion h.pieces h.motion_int ki km,
      mul_nonneg hg (show 0 ≤ ∫ s, b.W (h.Z T₀ s).1 ∂Q from integral_nonneg fun s => hw _),neg_le_abs (∫ s, b.signed (h.Z T₀ s) ∂Q)]
  curvature := le_rfl
  gaussian := le_rfl
  resets := h.rejections hd hg ht hle
  accounting := h.ledger.calls.2.2.2

end BPS.Blocks
