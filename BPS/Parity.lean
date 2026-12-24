module

public import BPS.Decay
public import BPS.Geometry

/-! The parity energy in dimensionless time. The generator identities and
elliptic estimates are analytic inputs; the dissipation inequality is a conclusion. -/

public section
open Real Set
open scoped RealInnerProductSpace
namespace BPS.Parity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bounded quantities needed to evaluate energy at a general L² time. -/
structure Trace (E : Type*) where
  z : ℝ
  even : E
  odd : E
  w : E

/-- A differentiable core test also has transport and bounce forms. -/
structure State (E : Type*) extends Trace E where
  transport : E
  proj : E
  bounce : E
  test : E

/-- Bounds from the elliptic and Gaussian calculations of §§E.3–E.4. -/
structure Bounds (s : State E) (A K : ℝ) : Prop where
  gap : ‖s.w‖ ≤ s.z
  transport : ‖s.transport‖ ≤ A*s.z
  proj : ‖s.proj‖ ≤ ‖s.odd‖
  test : ‖s.test‖ ≤ K*s.z

@[expose] noncomputable def energy (r : ℝ) (s : Trace E) :=
  (s.z^2 + ‖s.even‖^2 + ‖s.odd‖^2)/2 + 2*r*⟪s.w,s.odd⟫ + r^2*‖s.w‖^2

/-- Negative derivative before Cauchy–Schwarz, θ=2r, ω=2r², γ/√a=y+r. -/
@[expose] noncomputable def loss (r y : ℝ) (s : State E) :=
  (y+r)*(‖s.even‖^2+‖s.odd‖^2) + ‖s.bounce‖^2 - 2*r^2*⟪s.w,s.odd⟫ +
  2*r*(s.z^2 - ⟪s.even,s.transport⟫ - ⟪s.proj,s.odd⟫ +
    (y+r)*⟪s.w,s.odd⟫ + ⟪s.bounce,s.test⟫)

theorem lower {s : Trace E} {r : ℝ} (hr : 0 < r) (h : ‖s.w‖ ≤ s.z) :
    (1-2*r^2)*s.z^2 ≤ 2*energy r s := by
  have hw := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hxy := (abs_le.mp (abs_real_inner_le_norm s.w s.odd)).1
  unfold energy
  linarith only [sq_nonneg ‖s.even‖, sq_nonneg (‖s.odd‖ - 2*r*‖s.w‖),
    mul_le_mul_of_nonneg_left hw (sq_nonneg r), mul_le_mul_of_nonneg_left hxy hr.le]

theorem initial {s : Trace E} {r M : ℝ} (h : ‖s.w‖ ≤ s.z)
    (hx : s.even = 0) (hy : s.odd = 0) (hm : s.z^2 ≤ M) :
    2*energy r s ≤ (1+2*r^2)*M := by
  have hw := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hm
  simp only [energy, hx, hy, norm_zero, inner_zero_right]
  linarith only [hm, mul_le_mul_of_nonneg_left hw (sq_nonneg r)]

theorem dissipation {s : State E} {A K r : ℝ} (hr : 0 < r) (hy : 2*r < A)
    (hrate : r*(K^2+A+A^2/A) ≤ 1) (h : Bounds s A K) :
    2*r * energy r s.toTrace ≤ loss r A s := by
  have h1 := (abs_le.mp (abs_real_inner_le_norm s.even s.transport)).2.trans
    (mul_le_mul_of_nonneg_left h.transport (norm_nonneg _))
  have h2 := (abs_le.mp (abs_real_inner_le_norm s.proj s.odd)).2.trans
    (mul_le_mul_of_nonneg_right h.proj (norm_nonneg _))
  have h3 := (abs_le.mp (abs_real_inner_le_norm s.w s.odd)).1
  have h4 := (neg_le_neg (mul_le_mul_of_nonneg_left h.test (norm_nonneg s.bounce))).trans
    (abs_le.mp (abs_real_inner_le_norm s.bounce s.test)).1
  have h0 := Rates.dissipation s.z ‖s.even‖ ‖s.odd‖ ‖s.bounce‖ ‖s.w‖ A K r A hr hy
    (pow_le_pow_left₀ (norm_nonneg _) h.gap 2) hrate
  unfold energy loss
  linarith only [h0, mul_le_mul_of_nonneg_left h1 hr.le, mul_le_mul_of_nonneg_left h2 hr.le,
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hr.le (sub_nonneg.mpr hy.le)),
    mul_le_mul_of_nonneg_left h4 hr.le]

/-- The choices in §4.1. K is the square root of the bounce coefficient. -/
@[expose] noncomputable def transport (d : ℝ) := √2*(1+√d)
@[expose] noncomputable def bounce (d : ℝ) := √(√(8/π)*(1+√d))
@[expose] noncomputable def rate (d : ℝ) := 1 / (bounce d ^ 2 + 2*transport d)
@[expose] noncomputable def variance (C ξ : ℝ) := C/4+(C-1)*ξ^2
@[expose] noncomputable def amplitude (d M V : ℝ) :=
  √((1+2*(rate d)^2)*M*V/(1-2*(rate d)^2))
@[expose] noncomputable def horizon (d M V ξ : ℝ) :=
  max 0 (log (amplitude d M V / ξ)) / rate d

theorem parameters {d : ℝ} (hd : 1 ≤ d) :
    0 < rate d ∧ rate d ≤ 1/4 ∧ 2*rate d < transport d ∧
    rate d * (bounce d^2 + transport d + transport d^2 / transport d) ≤ 1 := by
  have h1 : 1 ≤ √d := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
  have h2 : 1 ≤ √(2:ℝ) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have ht : 2 ≤ transport d := by unfold transport; nlinarith
  have ht' : 0 < transport d := by linarith
  have hp : 4 ≤ bounce d ^ 2 + 2*transport d := by linarith [sq_nonneg (bounce d)]
  have hq : 0 < bounce d ^ 2 + 2*transport d := by linarith
  have h : rate d ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hp
  refine ⟨one_div_pos.mpr hq, h, by linarith, ?_⟩
  rw [sq (transport d), mul_div_cancel_right₀ _ ht'.ne',
    show bounce d ^ 2 + transport d + transport d = bounce d ^ 2 + 2*transport d by ring,
    rate, div_mul_cancel₀ _ hq.ne']

theorem at_horizon {d M V ξ Z : ℝ} (hd : 1 ≤ d) (hm : 0 ≤ M) (hv : 0 ≤ V) (hx : 0 < ξ)
    (hdcy : (1-2*rate d^2)*Z ≤ (1+2*rate d^2)*M *
      exp (-(2*rate d*horizon d M V ξ))) :
    Z*V ≤ ξ^2 := by
  obtain ⟨hr,hu,_⟩ := parameters hd
  let r := rate d
  let T := horizon d M V ξ
  have hp : 0 < 1 - 2*r^2 := by unfold r; nlinarith
  have hs := Decay.horizon (B := amplitude d M V) (T := T) hr hx le_rfl
  have hs2 := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ amplitude d M V from sqrt_nonneg _) (exp_pos _).le) hs 2
  rw [mul_pow, amplitude, sq_sqrt (div_nonneg (by positivity) hp.le),
    ← exp_nat_mul, div_mul_eq_mul_div, div_le_iff₀ hp] at hs2
  push_cast at hs2
  rw [show (2:ℝ) * -(rate d*T) = -(2*r*T) by unfold r; ring] at hs2
  apply le_of_mul_le_mul_left _ hp
  change (1+2*r^2)*M*V * exp (-(2*r*T)) ≤ ξ^2*(1-2*r^2) at hs2
  linarith only [hs2, mul_le_mul_of_nonneg_right hdcy hv]

/-- Position error budget at the centered horizon. No assumption of dissipation,
initial/final energy comparison, or scalar rate feasibility is needed. -/
theorem budget {d M V ξ : ℝ} (hd : 1 ≤ d) (hm : 0 ≤ M) (hv : 0 ≤ V) (hx : 0 < ξ)
    (s : ℝ → State E)
    (hbound : ∀ t, 0 ≤ t → Bounds (s t) (transport d) (bounce d))
    (he : (s 0).even = 0) (ho : (s 0).odd = 0) (hz : (s 0).z^2 ≤ M)
    (hc : ContinuousOn (fun t => energy (rate d) (s t).toTrace) (Ici 0))
    (hg : ∀ t, 0 < t → HasDerivAt (fun u => energy (rate d) (s u).toTrace)
      (-loss (rate d) (transport d) (s t)) t) :
    (s (horizon d M V ξ)).z^2 * V ≤ ξ^2 := by
  obtain ⟨hr,hu,hy,hfeas⟩ := parameters hd
  let r := rate d
  let T := horizon d M V ξ
  have hT : 0 ≤ T := div_nonneg (le_max_left _ _) hr.le
  have h := Decay.dissipation_to_decay (k := 2*r) hT hc hg (fun t ht => by
    linarith only [dissipation hr hy hfeas (hbound t ht.le)])
  have hi := initial (s := (s 0).toTrace) (r := r) (hbound 0 le_rfl).gap he ho hz
  have hl := lower (s := (s T).toTrace) hr (hbound T hT).gap
  have hdcy : (1-2*r^2)*(s T).z^2 ≤ (1+2*r^2)*M * exp (-(2*r*T)) := by
    linarith only [hl, h, mul_le_mul_of_nonneg_right hi (exp_pos (-(2*r*T))).le]
  exact at_horizon hd hm hv hx hdcy

end BPS.Parity
