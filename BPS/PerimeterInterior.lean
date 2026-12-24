module

public import BPS.Proposal
public import BPS.Surface
public import Mathlib.Analysis.Calculus.Rademacher

/-!
Pointwise first variation from inside the domain. On any ball whose
one-unit enlargement is interior we need only a local Lipschitz constant;
it disappears as the dilation goes to zero.
-/

public section
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology NNReal
namespace BPS.Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem support {f : E → ℝ} {S : Set E} {x z : E}
    (h : ConvexOn ℝ S f) (hx : x ∈ S) (hz : z ∈ S)
    (hd : DifferentiableAt ℝ f x) :
    f x - f z ≤ ‖gradient f x‖ * ‖x-z‖ := by
  have hl : HasDerivAt (fun t : ℝ => x + t • (z-x)) (z-x) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (z-x)).const_add x
  have hF : HasDerivAt (fun t : ℝ => f (x + t • (z-x))) (fderiv ℝ f x (z-x)) 0 := by
    have h0 : DifferentiableAt ℝ f (x + (0:ℝ) • (z-x)) := by simpa using hd
    have h' := h0.hasFDerivAt.comp_hasDerivAt 0 hl
    simp only [Function.comp_def,zero_smul,add_zero] at h'
    exact h'
  have hS : fderiv ℝ f x (z-x) ≤ f z - f x := by
    have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp
      (hF.hasDerivWithinAt (s := Ioi 0))
    apply le_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    have hc := h.2 hx hz (sub_nonneg.mpr ht.2) ht.1.le (show 1-t+t = 1 by ring)
    rw [slope_def_field,sub_zero,zero_smul,add_zero,div_le_iff₀ ht.1,
      show x + t • (z-x) = (1-t) • x + t • z by module]
    simp only [smul_eq_mul] at hc
    linarith
  have hlow := neg_le_abs ⟪gradient f x,z-x⟫
  have hbound := hlow.trans (abs_real_inner_le_norm _ _)
  rw [inner_gradient_left,norm_sub_rev z x] at hbound
  linarith

theorem exp_diff_bound {a C d : ℝ} (ha : a ≤ d) (hc : a ≤ C) (hd : 0 ≤ d) :
    exp a ≤ 1 + exp C * d := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-a)) (exp_pos a).le
  rw [mul_add,← exp_add,add_neg_cancel,exp_zero] at h
  linarith only [h,mul_le_mul_of_nonneg_left ha (exp_pos a).le,
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr hc) hd]

end BPS.Perimeter

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

omit [MeasurableSpace E] [BorelSpace E] in
theorem interior_point {c : E} {R t : ℝ} {x : E} {L : ℝ≥0}
    (hh : LipschitzOnWith L b.h (Metric.ball c (R+1)))
    (hx : x ∈ Metric.ball c R) (hs : x ∈ b.S)
    (hd : DifferentiableAt ℝ b.h x) (ht : 0 ≤ t) (hst : b.scale*t < 1) :
    b.A x t ≤ b.A x 0 + b.scale*t * exp (L*b.scale*t) * b.slopeDensity x := by
  have hs0 := b.nonneg x 0 le_rfl
  have hst0 := mul_nonneg b.scales.1.le ht
  apply csSup_le (show (b.levels 0 x t).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro a (rfl|⟨z,hz,w,hw,hc,rfl⟩)
  · unfold slopeDensity
    positivity
  have hdist : ‖x-z‖ ≤ b.scale*t :=
    le_of_sq_le_sq (by linarith [sq_nonneg w]) hst0
  have hx' := Metric.mem_ball.mp hx
  have hx1 : x ∈ Metric.ball c (R+1) := Metric.mem_ball.mpr (by linarith)
  have hz1 : z ∈ Metric.ball c (R+1) := by
    apply Metric.mem_ball.mpr
    rw [← dist_eq_norm] at hdist
    linarith [dist_triangle z x c,dist_comm x z]
  have hbound := hh.dist_le_mul x hx1 z hz1
  rw [Real.dist_eq,dist_eq_norm] at hbound
  have hgrad : b.h x - b.h z ≤ ‖gradient b.h x‖ * (b.scale*t) :=
    (Perimeter.support b.convex hs hz hd).trans
      (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  have hloc : b.h x - b.h z ≤ L*b.scale*t := by
    rw [mul_assoc]
    exact (le_abs_self _).trans (hbound.trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg))
  have h := Perimeter.exp_diff_bound hgrad hloc (mul_nonneg (norm_nonneg _) hst0)
  have he : b.raw x z = exp (b.h x-b.h z) * b.A x 0 := by
    rw [target,ite_eq_left hs,raw,raw,← exp_add]
    congr 1
    ring
  rw [zero_mul,exp_zero,one_mul,he,slopeDensity]
  exact (mul_le_mul_of_nonneg_right h hs0).trans (le_of_eq (by ring))

theorem interior_ball {c : E} {R : ℝ}
    (hS : Metric.closedBall c (R+1) ⊆ interior b.S) :
    ∃ L : ℝ, ∀ t, 0 ≤ t → b.scale*t < 1 →
      ∀ᵐ x, x ∈ Metric.ball c R →
      b.A x t ≤ b.A x 0 + b.scale*t * exp (L*b.scale*t) * b.slopeDensity x := by
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall c (R+1)) (b.convex.locallyLipschitzOn_interior.mono hS)
  have hl := hL.mono Metric.ball_subset_closedBall
  refine ⟨L,fun t ht hst => ?_⟩
  filter_upwards [hl.ae_differentiableWithinAt_of_mem (μ := volume)] with x hd hx
  have hx1 : x ∈ Metric.ball c (R+1) :=
    Metric.ball_subset_ball (by linarith : R ≤ R+1) hx
  exact b.interior_point hl hx (interior_subset (hS (Metric.ball_subset_closedBall hx1)))
    ((hd hx1).differentiableAt (Metric.isOpen_ball.mem_nhds hx1)) ht hst

end BPS.Blocks
