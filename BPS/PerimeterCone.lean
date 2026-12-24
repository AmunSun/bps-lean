module

public import BPS.PerimeterInterior
public import BPS.PerimeterSweep

/-!
First-order cones at smooth points of a convex body, using the
differential of the gauge on any transversal.
-/

public section
open MeasureTheory Set Real Filter Submodule
open scoped ENNReal Topology InnerProductSpace RealInnerProductSpace

namespace BPS.Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

@[expose] def Cone (C : Set E) (L : ℝ) (x : E) : Prop :=
  ∃ (u : E) (r : ℝ), ‖u‖ = 1 ∧ 0 < r ∧
    ∀ z, ‖z-(x-r • (L • u))‖ ≤ r → z ∈ interior C

theorem smooth_cone {f : E → ℝ} {v : E} {L : ℝ}
    (hc : ConvexOn ℝ univ f) (hd : DifferentiableAt ℝ f v)
    (hv : f 0 < f v) (hL : 1 < L) :
    ∃ (u : E) (r : ℝ), ‖u‖ = 1 ∧ 0 < r ∧
      ∀ z : E, ‖z‖ ≤ r → f (v-r • (L • u)+z) < f v := by
  let g := gradient f v
  have hg : 0 < ‖g‖ := by
    by_contra! hn
    have h := support hc (mem_univ v) (mem_univ 0) hd
    change f v - f 0 ≤ ‖g‖ * ‖v-0‖ at h
    exact (not_lt_of_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg hn (norm_nonneg _))))
      (sub_pos.mpr hv)
  let u := ‖g‖⁻¹ • g
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hg),inv_mul_cancel₀ hg.ne']
  have hu' : ⟪g,u⟫ = ‖g‖ := by
    unfold u
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hg.ne']
  let ε := (L-1) * ‖g‖ / (2*(L+1))
  have hLp : 0 < L := by linarith
  have hε : 0 < ε := by unfold ε; exact div_pos (mul_pos (sub_pos.mpr hL) hg) (by positivity)
  have hgrad : HasGradientAt f g v := hd.hasGradientAt
  rw [hasGradientAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hgrad
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (hgrad hε)
  let r := ρ / (2*(L+1))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨u,r,hu,hr,?_⟩
  intro z hz
  let y := v-r • (L • u)+z
  have hy : y-v = z - r • (L • u) := by unfold y; abel
  have hdist : ‖y-v‖ ≤ r*(L+1) := by
    rw [hy]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,
      abs_of_pos hLp,hu]
    linarith
  have hy' : y ∈ Metric.ball v ρ := by
    rw [Metric.mem_ball,dist_eq_norm]
    have hr' : r * (2*(L+1)) = ρ := div_mul_cancel₀ _ (by positivity)
    linarith
  have hh := hball hy'
  have hb : f y - f v - ⟪g,y-v⟫ ≤ ε * (r*(L+1)) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact hh.trans (mul_le_mul_of_nonneg_left hdist hε.le)
  have hz' := (le_abs_self _).trans (abs_real_inner_le_norm g z)
  rw [hy,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hu'] at hb
  have he : ε * (2*(L+1)) = (L-1)*‖g‖ := div_mul_cancel₀ _ (by positivity)
  change f y < _
  linarith only [hb,hz',mul_le_mul_of_nonneg_left hz hg.le,
    congrArg (fun a => a*r) he, mul_pos (mul_pos (sub_pos.mpr hL) hg) hr]


end BPS.Perimeter
