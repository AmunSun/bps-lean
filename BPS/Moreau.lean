module

public import BPS.Geometry
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Moreau regularization on the effective domain. We use inverse bandwidths:
zero curvature for the omitted first block and max (4P²) (2α) for the residual. -/

public section
open Filter Set Real
open scoped Topology RealInnerProductSpace
namespace BPS.Moreau

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-- The availability of the block proximal oracle is expressed by its
minimization specification. No derivative of the block is needed. -/
structure Block (S : Set E) (f : E → ℝ) (p : E → E) (L : ℝ) : Prop where
  convex : ConvexOn ℝ S f
  nonneg : 0 ≤ L
  mem : ∀ x, p x ∈ S
  best : ∀ x, IsMinOn (fun z => f z + L * ‖x-z‖^2 / 2) S (p x)

@[expose] noncomputable def value (f : E → ℝ) (p : E → E) (L : ℝ) (x : E) :=
  f (p x) + L * ‖x-p x‖^2 / 2
@[expose] noncomputable def grad (p : E → E) (L : ℝ) (x : E) := L • (x-p x)

@[expose] def Model (V : E → ℝ) (G : E → E) (L : ℝ) : Prop :=
  ∀ x y, 0 ≤ V y - V x - ⟪G x, y-x⟫ ∧
    V y - V x - ⟪G x, y-x⟫ ≤ L * ‖y-x‖^2 / 2

variable {S : Set E} {f V : E → ℝ} {p G : E → E} {L : ℝ}

/-- Compare to points on the segment from p x to z before taking t ↓ 0. -/
theorem Block.support (h : Block S f p L) (x : E) {z : E} (hz : z ∈ S) :
    ⟪grad p L x, z-p x⟫ ≤ f z - f (p x) := by
  let C := L * ‖z-p x‖^2 / 2
  have ht : Tendsto (fun t : ℝ => f z - f (p x) + t*C) (𝓝[>] 0)
      (𝓝 (f z - f (p x))) := by
    simpa using (show Continuous (fun t : ℝ => f z - f (p x) + t*C) by
      fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht'
  have ht0 : 0 < t := ht'.1
  have ht1 := sub_nonneg.mpr ht'.2
  have he : 1-t+t = 1 := by ring
  have hm := h.best x (h.convex.1 (h.mem x) hz ht1 ht0.le he)
  have hc := h.convex.2 (h.mem x) hz ht1 ht0.le he
  simp only [smul_eq_mul] at hc
  change f (p x) + L * ‖x-p x‖^2 / 2 ≤
    f ((1-t) • p x + t • z) + L * ‖x-((1-t) • p x + t • z)‖^2 / 2 at hm
  rw [show x-((1-t) • p x + t • z) = x-p x - t • (z-p x) by module,
    norm_sub_sq_real (x-p x), real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hm
  rw [grad,real_inner_smul_left]
  apply le_of_mul_le_mul_left _ ht0
  unfold C
  linarith only [hm,hc]

theorem Block.model (h : Block S f p L) : Model (value f p L) (grad p L) L := by
  intro x y
  have hlo := h.support x (h.mem y)
  have hhi := h.best y (h.mem x)
  change value f p L y ≤ f (p x) + L*‖y-p x‖^2 / 2 at hhi
  constructor
  · have e : y-x = (y-p y)-(x-p x)+(p y-p x) := by abel
    rw [e,inner_add_right,inner_sub_right]
    have hsq := mul_nonneg h.nonneg (sq_nonneg ‖(x-p x)-(y-p y)‖)
    rw [norm_sub_sq_real] at hsq
    simp only [value,grad,real_inner_smul_left,real_inner_self_eq_norm_sq] at hlo ⊢
    linarith only [hsq,hlo]
  · rw [show y-p x = x-p x + (y-x) by abel, norm_add_sq_real] at hhi
    simp only [value,grad,real_inner_smul_left] at hhi ⊢
    linarith only [hhi]

theorem Model.convex (h : Model V G L) : ConvexOn ℝ univ V := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have he : a * ⟪G z,x-z⟫ + b * ⟪G z,y-z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
    change ⟪G z,z-z⟫ = 0
    simp
  change V z ≤ a*V x + b*V y
  linarith only [he, congrArg (fun c => c * V z) hab,
    mul_nonneg ha (h z x).1, mul_nonneg hb (h z y).1]

theorem Model.gradient [CompleteSpace E] (h : Model V G L) (x : E) :
    HasGradientAt V (G x) x := by
  rw [hasGradientAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Continuous (fun y : E => L*‖y-x‖/2) := by fun_prop
  have ht : L*‖x-x‖/2 < ε := by simpa
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht)] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (h x y).1]
  apply (h x y).2.trans
  linarith only [mul_le_mul_of_nonneg_right hy.le (norm_nonneg (y-x))]

/-- Descent for V minus the supporting affine function at y. -/
theorem Model.descent (h : Model V G L) (hL : 0 < L) (x y : E) :
    ‖G x - G y‖^2 ≤ 2*L*(V x - V y - ⟪G y,x-y⟫) := by
  let w := G x - G y
  let z := x - L⁻¹ • w
  have hl := (h y z).1
  have hu := (h x z).2
  have he : z-y = (x-y)+(z-x) := by abel
  have hz : z-x = -(L⁻¹ • w) := by unfold z; abel
  rw [he,inner_add_right] at hl
  have hf : 0 ≤ V x - V y - ⟪G y,x-y⟫ + ⟪w,z-x⟫ + L*‖z-x‖^2/2 := by
    rw [show w = G x - G y from rfl,inner_sub_left]
    linarith only [hl,hu]
  rw [hz,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)] at hf
  field_simp at hf
  change ‖w‖^2 ≤ _
  linarith only [hf]

theorem Model.lipschitz (h : Model V G L) (hL : 0 < L) (x y : E) :
    ‖G x - G y‖ ≤ L*‖x-y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (h.descent hL x y).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (h y x).2 hL.le]

theorem Model.slope (h : Model V G L) (hL : 0 < L) (hn : ∀ x, 0 ≤ V x)
    (x v : E) : ⟪v,G x⟫^2 ≤ ‖v‖^2 * (2*L*V x) := by
  have hb : ‖G x‖^2 ≤ 2*L*V x := by
    have ht := (h x (x - L⁻¹ • G x)).2
    rw [show x - L⁻¹ • G x - x = -(L⁻¹ • G x) by abel,inner_neg_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL)] at ht
    field_simp at ht
    linarith only [ht, mul_nonneg hL.le (hn (x - (1/L) • G x))]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v (G x)) 2
  rw [sq_abs,mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))

/-- Pullback through the linear block, with the actual adjoint. -/
theorem Model.pull [CompleteSpace E] [CompleteSpace D] (h : Model V G L) (hL : 0 ≤ L)
    (K : D →L[ℝ] E) : Model (fun x => V (K x))
    (fun x => K.adjoint (G (K x))) (L*‖K‖^2) := by
  intro x y
  rw [ContinuousLinearMap.adjoint_inner_left, map_sub]
  refine ⟨(h _ _).1,(h _ _).2.trans ?_⟩
  have he := pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm (y-x)) 2
  rw [map_sub,mul_pow] at he
  linarith only [mul_le_mul_of_nonneg_left he hL]

@[expose] noncomputable def quad (α : ℝ) (o x : E) := α*‖x-o‖^2/2

theorem quadratic (α : ℝ) (o : E) (hα : 0 ≤ α) :
    Model (quad α o) (fun x => α • (x-o)) α := by
  intro x y
  have he : quad α o y - quad α o x - ⟪α • (x-o),y-x⟫ = α*‖y-x‖^2/2 := by
    unfold quad
    rw [show y-o = x-o+(y-x) by abel,norm_add_sq_real,real_inner_smul_left]
    ring
  rw [he]
  exact ⟨by positivity, le_rfl⟩

theorem Model.combine {W : E → ℝ} {H : E → E} {B α β : ℝ} (o : E) (shift : ℝ)
    (h : Model V G L) (h' : Model W H B) (ha : 0 ≤ α) (hb : L+α+B ≤ β) :
    Model (fun x => V x + quad α o x + W x - shift)
      (fun x => G x + α • (x-o) + H x) β := by
  intro x y
  have hq := quadratic α o ha x y
  rw [inner_add_left,inner_add_left]
  constructor
  · linarith only [(h x y).1,(h' x y).1,hq.1]
  · linarith only [(h x y).2,(h' x y).2,hq.2,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖y-x‖)]

end BPS.Moreau
