module

public import BPS.Finite

/-! The application of the integral Prékopa–Leindler inequality to the
two-block slices. The integral inequality is proved in PrekopaLimit. -/

public section
open MeasureTheory Set Real Filter
namespace BPS

/-- Integral form, stated only on the positive supports to include constraints. -/
@[expose] def Prekopa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (m : Measure E) : Prop :=
  ∀ (f g h : E → ℝ) (a c : ℝ), 0 ≤ a → 0 ≤ c → a+c = 1 →
    Integrable f m → Integrable g m → Integrable h m →
    (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ h x) →
    0 < (∫ x, f x ∂m) → 0 < (∫ x, g x ∂m) → 0 < (∫ x, h x ∂m) →
    (∀ x y, 0 < f x → 0 < g y →
      exp (a*log (f x) + c*log (g y)) ≤ h (a • x + c • y)) →
    a*log (∫ x, f x ∂m) + c*log (∫ x, g x ∂m) ≤ log (∫ x, h x ∂m)

namespace Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] (b : Blocks E D)

theorem approx {x : E} {s r : ℝ} (hs : 0 ≤ s) (h : exp r < b.A x s) :
    ∃ z ∈ b.S, ‖x-z‖ ≤ b.scale*s ∧ r < -(b.base x + b.h z) := by
  obtain ⟨u,hu,hr⟩ := (lt_csSup_iff (b.bounded le_rfl hs x) ⟨0,Or.inl rfl⟩).mp h
  rcases hu with rfl|⟨z,hz,w,hw,hc,rfl⟩
  · exact ((exp_pos r).not_ge hr.le).elim
  rw [zero_mul,exp_zero,one_mul,raw,exp_lt_exp] at hr
  exact ⟨z,hz,le_of_sq_le_sq (by nlinarith) (mul_nonneg b.scales.1.le hs),hr⟩

theorem combine {x y z w : E} {s t a c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a+c = 1)
    (hz : z ∈ b.S) (hw : w ∈ b.S) (hx : ‖x-z‖ ≤ b.scale*s) (hy : ‖y-w‖ ≤ b.scale*t) :
    exp (a*(-(b.base x+b.h z)) + c*(-(b.base y+b.h w))) ≤
      b.A (a • x + c • y) (a*s+c*t) := by
  have hu := b.convex.1 hz hw ha hc hac
  have hb : ‖a • x + c • y - (a • z + c • w)‖ ≤ b.scale*(a*s+c*t) := by
    rw [add_sub_add_comm,← smul_sub,← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ha,abs_of_nonneg hc]
    linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hc]
  refine le_trans ?_ (b.feasible hu _ (by positivity) hb)
  have h1 := b.convex.2 hz hw ha hc hac
  have h2 := b.base_convex.2 (mem_univ x) (mem_univ y) ha hc hac
  simp only [smul_eq_mul] at h1 h2
  rw [raw,exp_le_exp]
  unfold base at *
  linarith only [h1,h2]

theorem interpolate {s t a c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a+c = 1)
    (x y : E) (hx : 0 < b.A x s) (hy : 0 < b.A y t) :
    exp (a*log (b.A x s) + c*log (b.A y t)) ≤ b.A (a • x+c • y) (a*s+c*t) := by
  let R := a*log (b.A x s) + c*log (b.A y t)
  have hl (r : ℝ) (hr : r < R) : exp r ≤ b.A (a • x+c • y) (a*s+c*t) := by
    obtain ⟨z,hz,hz',hz''⟩ := b.approx hs
      (show exp (log (b.A x s) - (R-r)) < b.A x s by rw [← lt_log_iff_exp_lt hx]; linarith)
    obtain ⟨w,hw,hw',hw''⟩ := b.approx ht
      (show exp (log (b.A y t) - (R-r)) < b.A y t by rw [← lt_log_iff_exp_lt hy]; linarith)
    apply le_trans _ (b.combine hs ht ha hc hac hz hw hz' hw')
    rw [exp_le_exp]
    have e : a*log (b.A x s) + c*log (b.A y t) = R := rfl
    linarith only [mul_le_mul_of_nonneg_left hz''.le ha,mul_le_mul_of_nonneg_left hw''.le hc,
      congrArg (fun u => u*(R-r)) hac,e]
  apply le_of_tendsto ((continuous_exp.continuousWithinAt (s := Iio R) (x := R)).tendsto)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hl r hr

theorem concave [MeasurableSpace E] {m : Measure E} (pl : Prekopa m)
    (hz : 0 < ∫ x, b.A x 0 ∂m)
    (hi : ∀ t, 0 ≤ t → Integrable (fun x => b.A x t) m) :
    ConcaveOn ℝ (Ici 0) (fun t => log (b.mass m 0 t)) := by
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < b.mass m 0 t :=
    hz.trans_le (integral_mono (hi 0 le_rfl) (hi t ht) (fun x => b.grows x le_rfl ht ht))
  refine ⟨convex_Ici _,?_⟩
  intro s hs t ht a c ha hc hac
  have hu := add_nonneg (mul_nonneg ha (mem_Ici.mp hs)) (mul_nonneg hc (mem_Ici.mp ht))
  exact pl _ _ _ _ _ ha hc hac (hi s hs) (hi t ht) (hi _ hu)
    (fun x => b.nonneg x _ hs) (fun x => b.nonneg x _ ht) (fun x => b.nonneg x _ hu)
    (hp s hs) (hp t ht) (hp _ hu) (b.interpolate hs ht ha hc hac)

end Blocks
end BPS
