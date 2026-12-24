module

public import BPS.Reversal
public import BPS.Race

/-! A one-leg inequality for the very same charge as Algorithm 1.
We add the two estimates of §4.2 before summing over legs. Multiplication
by 20√(βd) avoids any division by the velocity or the candidate rate. -/

public section
open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace BPS.Leg

@[expose] noncomputable def A (β d : ℝ) := 20*√(β*d)
@[expose] noncomputable def K (β γ : ℝ) := 11*β/γ
@[expose] noncomputable def C (β d γ : ℝ) := A β d*γ + 71*β*d

theorem scalar {β d γ v u s y : ℝ} (hb : 0 < β) (hd : 0 < d) (hg : 0 < γ)
    (hv : 0 ≤ v) (hu : 0 ≤ u) (hs : s ≤ y) (hy : y ≤ s+β*v^2*u)
    (w n h : ℝ) :
    let a := A β d
    let k := K β γ
    let c := C β d γ
    let σ := β*v^2
    let l := max y 0
    let r := Race.upper s σ u
    let p := n + γ*w + c*h
    γ*(p+a+k*d) + l*(p+a-y+k*v^2) + (r-l)*(p+a+y+k*v^2) +
      (σ + γ*y - c + a*deriv (Reset.R σ) u) ≤
      (γ+r)*(p+(s+σ*u)+k*v^2+a*Reset.R σ u) := by
  let σ := β*v^2
  let l := max y 0
  let r := Race.upper s σ u
  have hr : 0 ≤ r := le_max_right _ _
  have hl : 0 ≤ l := le_max_right _ _
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have he : r-l ≤ σ*u := by
    apply sub_le_iff_le_add.mpr
    apply max_le _ (by positivity)
    linarith only [hs,show y ≤ l from le_max_left _ _]
  have hrj := Reset.drift_bound hb.le hv hu he hl hg.le
  unfold Reset.drift at hrj
  have ha : 0 ≤ A β d := by unfold A; positivity
  have hB := sq_sqrt (show 0 ≤ β*d by positivity)
  have hc : √(2*β/π) ≤ √β := sqrt_le_sqrt
    ((div_le_iff₀ pi_pos).mpr (by nlinarith [pi_gt_three]))
  have hres : A β d*((r-l)+deriv (Reset.R σ) u-((r-l)+l+γ)*Reset.R σ u)
      ≤ 10*β*(v^2+d) := by
    refine (mul_le_mul_of_nonneg_left (hrj.trans (mul_le_mul_of_nonneg_right hc hv)) ha).trans ?_
    rw [A,sqrt_mul hb.le]
    linarith only [mul_nonneg hb.le (sq_nonneg (v-√d)),
      congrArg (fun z => β*z) (sq_sqrt hd.le),
      congrArg (fun z => z*√d*v) (sq_sqrt hb.le)]
  have heq : l*y = l^2 := by
    rcases le_total y 0 with h|h
    · simp [l,max_eq_right h]
    simp [l,max_eq_left h,sq]
  have htrue : A β d*l - 2*l*y ≤ 50*β*d := by
    unfold A
    linarith only [heq,hB,sq_nonneg (l-5*√(β*d))]
  have hk : γ*K β γ = 11*β := by unfold K; field_simp
  have hy' : y ≤ s+σ*u := hy
  have hz := mul_le_mul_of_nonneg_left hy' (add_nonneg hg.le hr)
  change γ*(n+γ*w+C β d γ*h+A β d+K β γ*d) +
    l*(n+γ*w+C β d γ*h+A β d-y+K β γ*v^2) +
    (r-l)*(n+γ*w+C β d γ*h+A β d+y+K β γ*v^2) +
    (σ+γ*y-C β d γ+A β d*deriv (Reset.R σ) u) ≤
    (γ+r)*(n+γ*w+C β d γ*h+(s+σ*u)+K β γ*v^2+A β d*Reset.R σ u)
  unfold C
  linarith only [hres,htrue,hz,show σ = β*v^2 from rfl,
    congrArg (fun z => z*v^2) hk,congrArg (fun z => z*d) hk]

end BPS.Leg

namespace BPS.Blocks
open Leg

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    (b : Blocks E D)

abbrev Score (E : Type*) := E → E → ℝ → ℕ → ℝ

/-- The expected score for an event at age u, multiplied by its total rate.
F is evaluated after reflection or rejection, J averages the Gaussian refresh. -/
@[expose] noncomputable def branches (γ : ℝ) (F : Score E) (J : E → ℝ → ℕ → ℝ)
    (x v : E) (h : ℝ) (n : ℕ) (u : ℝ) :=
  let z := x + u • v
  let l := b.rate (z,v)
  let r := Race.upper ⟪v,b.G x⟫ (b.β*‖v‖^2) u
  γ*J z (h-u) (n+1) + l*F z (Geometry.reflect (b.G z) v) (h-u) (n+1) +
    (r-l)*F z v (h-u) (n+1)

/-- One censored transition. If h=0, it leaves the state and count unchanged. -/
@[expose] noncomputable def step (γ : ℝ) (F : Score E) (J : E → ℝ → ℕ → ℝ)
    (x v : E) (h : ℝ) (n : ℕ) :=
  let a := Race.alive ⟪v,b.G x⟫ (b.β*‖v‖^2) γ
  a h * F (x+h • v) v 0 n + ∫ u in (0:ℝ)..h, a u * b.branches γ F J x v h n u

@[expose] noncomputable def bank (d γ : ℝ) (x v : E) (h : ℝ) (n : ℕ) :=
  Leg.A b.β d*n + γ*b.W x + C b.β d γ*h + ⟪v,b.G x⟫ + Leg.K b.β γ*‖v‖^2

@[expose] noncomputable def freshBank (d γ : ℝ) (x : E) (h : ℝ) (n : ℕ) :=
  Leg.A b.β d*n + γ*b.W x + C b.β d γ*h + Leg.K b.β γ*d

theorem leg_step {d γ : ℝ} (hd : 0 < d) (hg : 0 < γ)
    (x v : E) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    b.step γ (b.bank d γ) (b.freshBank d γ) x v h n ≤ b.bank d γ x v h n := by
  let s := ⟪v,b.G x⟫
  let σ := b.β*‖v‖^2
  let a := Leg.A b.β d
  let c := C b.β d γ
  let k := Leg.K b.β γ
  let y := fun u : ℝ => ⟪v,b.G (x+u • v)⟫
  let p := fun u : ℝ => a*n + γ*b.W (x+u • v) + c*(h-u)
  let F := fun u => p u + (s+σ*u) + k*‖v‖^2 + a*Reset.R σ u
  let f := fun u => σ + γ*y u - c + a*deriv (Reset.R σ) u
  have hb := b.beta_pos
  have hσ : 0 ≤ σ := mul_nonneg hb.le (sq_nonneg _)
  have hr : Continuous (Reset.R σ) :=
    continuous_iff_continuousAt.mpr fun u => (Reset.ode hσ u).continuousAt
  have hc := b.continuous_G
  have hw : Continuous b.W :=
    (continuous_iff_continuousAt.mpr (fun z => (b.smooth.1 z).continuousAt)).sub continuous_const
  have hf : Continuous f := by
    unfold f y
    simp_rw [(Reset.ode hσ _).deriv]
    fun_prop
  have hder (u : ℝ) : HasDerivAt F (f u) u := by
    have hd1 := (((b.flight_derivative x v u).sub_const (sInf (range b.V))).const_mul γ).const_add (a*n)
    have hd2 := ((hasDerivAt_id' u).const_sub h).const_mul c
    have hd3 := ((hasDerivAt_id' u).const_mul σ).const_add s
    have hd4 := (Reset.ode hσ u).const_mul a
    convert ((((hd1.add hd2).add hd3).add_const (k*‖v‖^2)).add hd4) using 1
    · rfl
    unfold f y
    rw [(Reset.ode hσ u).deriv]
    ring
  have h0 : F 0 = b.bank d γ x v h n := by
    simp [F,p,Reset.zero hσ,bank,s,a,c,k]
  rw [← h0]
  refine Race.compare (s := s) (B := σ) (γ := γ)
    (c := b.bank d γ (x+h • v) v 0 n) (F := F) (f := f)
    (g := b.branches γ (b.bank d γ) (b.freshBank d γ) x v h n)
    hh hf hder ?_ ?_ ?_
  · change Continuous (fun u => b.branches γ (b.bank d γ) (b.freshBank d γ) x v h n u)
    simp only [branches,bank,freshBank,Geometry.flip,Geometry.speed,rate,signed,Race.upper]
    fun_prop
  · have h1 : y h ≤ s+σ*h := by
      exact (sub_le_iff_le_add'.mp (b.increment x v hh).2)
    have h2 := mul_nonneg (show 0 ≤ a by unfold a Leg.A; positivity) (Reset.bound hσ hh).1
    change a*n + γ*b.W (x+h • v) + c*0 + y h + k*‖v‖^2 ≤ F h
    unfold F p
    linarith only [h1,h2]
  · intro u hu
    have hy := b.increment x v hu
    have hs := Leg.scalar hb hd hg (norm_nonneg v) hu (sub_nonneg.mp hy.1)
      (sub_le_iff_le_add'.mp hy.2) (b.W (x+u • v)) (a*n) (h-u)
    simp only [branches,bank,freshBank,Geometry.flip,Geometry.speed,rate,signed,
      F,p,f,y,σ,s,c,k,a,Nat.cast_add,Nat.cast_one]
    convert hs using 1
    ring

theorem bank_lower {d γ : ℝ} (hd : 0 < d) (hg : 0 < γ) (hw : ∀ x, 0 ≤ b.W x)
    (x v : E) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    Leg.A b.β d*n + b.β/γ*‖v‖^2 ≤ b.bank d γ x v h n := by
  have hb := b.beta_pos
  have hc : 0 ≤ C b.β d γ := by unfold C Leg.A; positivity
  have hq := (b.model _).slope hb hw x v
  change ⟪v,b.G x⟫^2 ≤ ‖v‖^2 * (2*b.β*b.W x) at hq
  have hu : -γ*⟪v,b.G x⟫ ≤ γ^2*b.W x + b.β*‖v‖^2 := by
    have := hw x
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg γ),
      sq_nonneg (γ^2*b.W x-b.β*‖v‖^2),mul_nonneg (sq_nonneg γ)
        (mul_nonneg (mul_nonneg hb.le (sq_nonneg ‖v‖)) (hw x))]
  unfold bank Leg.K
  field_simp
  linarith only [hu,mul_nonneg hb.le (sq_nonneg ‖v‖),mul_nonneg hg.le (mul_nonneg hc hh)]

/-- Backward propagation of any function of speed. The value m is its
refresh mean. This works also for capped second moments. -/
@[expose] noncomputable def radial (g : ℝ → ℝ) (γ m : ℝ) (_ v : E) (h : ℝ) (_ : ℕ) :=
  m + exp (-γ*h)*(g ‖v‖-m)

theorem radial_step (g : ℝ → ℝ) (γ m : ℝ) (x v : E) (h : ℝ) (n : ℕ) :
    b.step γ (radial g γ m) (fun _ _ _ => m) x v h n = radial g γ m x v h n := by
  let F := fun u => m + exp (-γ*(h-u))*(g ‖v‖-m)
  let f := fun u => γ * exp (-γ*(h-u))*(g ‖v‖-m)
  have hc : Continuous f := by unfold f; fun_prop
  have hd (u : ℝ) : HasDerivAt F (f u) u := by
    convert (((((hasDerivAt_id' u).const_sub h).const_mul (-γ)).exp).mul_const
      (g ‖v‖-m)).const_add m using 1
    unfold f
    ring
  have he := Race.boundary ⟪v,b.G x⟫ (b.β*‖v‖^2) γ h hc hd
  have hb : b.branches γ (radial g γ m) (fun _ _ _ => m) x v h n =
      fun u => (γ+Race.upper ⟪v,b.G x⟫ (b.β*‖v‖^2) u)*F u - f u := by
    funext u
    simp only [branches,radial,Geometry.speed,F,f]
    ring
  simp only [step,hb]
  simpa only [F,sub_self,sub_zero,radial] using he

end BPS.Blocks
