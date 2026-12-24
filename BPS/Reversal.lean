module

public import BPS.Counting
public import BPS.Hazard

/-! Exact survival and reversal identities on a deterministic free flight. -/

public section
open Real MeasureTheory
open scoped RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    (b : Blocks E D)

theorem flight_derivative (x v : E) (u : ℝ) :
    HasDerivAt (fun t : ℝ => b.V (x+t • v)) ⟪v,b.G (x+u • v)⟫ u := by
  have hl : HasDerivAt (fun t : ℝ => x+t • v) v u := by
    simpa using (((hasDerivAt_id' u).smul_const v).const_add x)
  have hg := b.smooth.1 (x+u • v)
  rw [real_inner_comm,← hg.fderiv_apply]
  exact hg.differentiableAt.hasFDerivAt.comp_hasDerivAt u hl

theorem flight_integral (x v : E) (t : ℝ) :
    (∫ u in (0:ℝ)..t, ⟪v,b.G (x+u • v)⟫) = b.V (x+t • v)-b.V x := by
  have hc := b.continuous_G
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => b.flight_derivative x v u)
    ((show Continuous (fun u : ℝ => ⟪v,b.G (x+u • v)⟫) by fun_prop).intervalIntegrable _ _)]
  simp

@[expose] noncomputable def integrated (x v : E) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, b.rate (x+u • v,v)

theorem reverse (x v : E) (t : ℝ) :
    b.integrated x v t - b.integrated (x+t • v) (-v) t =
      b.V (x+t • v) - b.V x := by
  let f := fun u : ℝ => b.rate (x+u • v,v)
  let g := fun u : ℝ => b.rate (x+u • v,-v)
  have hc := b.continuous_G
  have hf : Continuous f := by unfold f rate signed; fun_prop
  have hg : Continuous g := by unfold g rate signed; fun_prop
  have hr : b.integrated (x+t • v) (-v) t = ∫ u in (0:ℝ)..t, g u := by
    have he : (fun u : ℝ => b.rate (x+t • v+u • (-v),-v)) = fun u => g (t-u) := by
      funext u
      unfold g
      rw [show x+t • v+u • (-v) = x+(t-u) • v by module]
    rw [integrated,he,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  rw [hr,← b.flight_integral]
  change (∫ u in (0:ℝ)..t, f u) - _ = _
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [f,g,rate,signed,inner_neg_left]
  rcases le_total ⟪v,b.G (x+u • v)⟫ 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

theorem balance (x v : E) (t γ : ℝ) :
    b.U x * exp (-(γ*t+b.integrated x v t)) =
      b.U (x+t • v)*exp (-(γ*t+b.integrated (x+t • v) (-v) t)) := by
  rw [U,U,← exp_add,← exp_add]
  congr 1
  linarith only [b.reverse x v t]

end BPS.Blocks
