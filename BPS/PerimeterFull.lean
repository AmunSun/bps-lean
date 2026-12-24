module

public import BPS.PerimeterInterior
public import BPS.PerimeterTail

/-!
The sharp average-slope bound on the full domain. The local Lipschitz
constant vanishes in the short-time limit, and the last weighted tail
vanishes as the ball grows. No exponential moment of the slope is assumed.
-/

public section
open MeasureTheory Set Real Filter
open scoped Topology
namespace BPS.Perimeter

theorem secant {F : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → 0 < F t)
    (hc : ConcaveOn ℝ (Ici 0) (fun t => log (F t))) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    s * (F 0 * ((log (F t) - log (F 0))/t)) ≤ F s - F 0 := by
  have ht := hs.trans_le hst
  have hz := hp 0 le_rfl
  have h := hc.2 (mem_Ici.mpr ht.le) (mem_Ici.mpr le_rfl) (div_nonneg hs.le ht.le)
    (sub_nonneg.mpr ((div_le_one ht).mpr hst)) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ _ ht.ne'] at h
  have h1 := log_le_sub_one_of_pos (div_pos (hp _ hs.le) hz)
  rw [log_div (hp _ hs.le).ne' hz.ne'] at h1
  have h2 : s/t*(log (F t) - log (F 0)) ≤ F s/F 0-1 := by linarith
  rw [show s * (F 0 * ((log (F t) - log (F 0))/t)) =
    (s/t*(log (F t)-log (F 0))) * F 0 by ring]
  refine (mul_le_mul_of_nonneg_right h2 hz.le).trans (le_of_eq ?_)
  rw [sub_mul,div_mul_cancel₀ _ hz.ne',one_mul]

theorem exp_tail {C s : ℝ} : exp (s*C) - 1 ≤ s * (C * exp (s*C)) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(s*C))) (exp_pos (s*C)).le
  rw [mul_add,← exp_add,add_neg_cancel,exp_zero] at h
  linarith

end BPS.Perimeter

namespace BPS.Blocks

open BPS.Perimeter

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

theorem split_interior {c : E} {s R L : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hsl : Integrable b.slopeDensity)
    (hi : ∀ t, 0 ≤ t → Integrable (fun x => b.A x t))
    (hl : ∀ᵐ x, x ∈ Metric.ball c R →
      b.A x s ≤ b.A x 0 + b.scale*s * exp (L*b.scale*s) * b.slopeDensity x) :
    (∫ x, b.A x s) - (∫ x, b.A x 0) ≤
      (∫ x, tail c R x * b.A x s) - (∫ x, tail c R x * b.A x 0) +
      b.scale*s * exp (L*b.scale*s) * ∫ x, b.slopeDensity x := by
  have h0 := hi 0 le_rfl
  have h1 := hi s hs.le
  have g0 := tail_integrable h0 hR c
  have g1 := tail_integrable h1 hR c
  erw [← integral_sub h1 h0,← integral_sub g1 g0,← integral_const_mul,
    ← integral_add (g1.sub g0) (hsl.const_mul _)]
  refine integral_mono_ae (h1.sub h0) ((g1.sub g0).add (hsl.const_mul _)) ?_
  filter_upwards [hl] with x hx
  simp only [Pi.sub_apply]
  rw [← mul_sub]
  have hm : b.A x 0 ≤ b.A x s := b.grows x le_rfl hs.le hs.le
  by_cases h : x ∈ Metric.ball c R
  · exact (sub_le_iff_le_add'.mpr (hx h)).trans
      (le_add_of_nonneg_left (mul_nonneg (tail_nonneg hR c x) (sub_nonneg.mpr hm)))
  have he : 1 ≤ ‖x-c‖ / R := by
    rw [one_le_div hR,← dist_eq_norm]
    exact le_of_not_gt h
  rw [tail,min_eq_left he,one_mul]
  apply le_add_of_nonneg_right
  have hs0 := b.nonneg x 0 le_rfl
  have hp := b.scales.1
  unfold slopeDensity
  positivity

theorem ball_secant {c : E} {r H M R t : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hball : ∀ w, ‖w-c‖ ≤ r → w ∈ b.S ∧ b.h w ≤ H)
    (hmin : ∀ y ∈ b.S, M ≤ b.base y + b.h y)
    (hz : 0 < ∫ x, b.A x 0) (ht : 0 < t)
    (hsl : Integrable b.slopeDensity)
    (hi : ∀ s, 0 ≤ s → Integrable (fun x => b.A x s))
    (hS : Metric.closedBall c (R+1) ⊆ interior b.S) :
    (∫ x, b.A x 0) * ((log (∫ x, b.A x t) - log (∫ x, b.A x 0))/t) ≤
      ((b.scale/r) * (Module.finrank ℝ E + 1 + (b.base c+H-M))) *
      (∫ x, tail c R x * b.A x 0) + b.scale * ∫ x, b.slopeDensity x := by
  let C := (b.scale/r) * (Module.finrank ℝ E + 1 + (b.base c+H-M))
  let Z := ∫ x, tail c R x * b.A x 0
  let S := ∫ x, b.slopeDensity x
  have hz' : 0 ≤ Z := integral_nonneg (fun x =>
    mul_nonneg (tail_nonneg hR c x) (b.nonneg x _ le_rfl))
  have hpos (s : ℝ) (hu : 0 ≤ s) : 0 < ∫ x, b.A x s :=
    hz.trans_le (integral_mono (hi 0 le_rfl) (hi s hu)
      (fun x => b.grows x (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu))
  have hc := b.concave (PL.integral (μ := volume)) hz hi
  obtain ⟨L,hL⟩ := b.interior_ball hS
  have hlim : Tendsto (fun s => C * exp (s*C) * Z + b.scale * exp (L*b.scale*s) * S)
      (𝓝[>] 0) (𝓝 (C*Z + b.scale*S)) := by
    simpa using (show Continuous (fun s => C * exp (s*C) * Z +
      b.scale * exp (L*b.scale*s) * S) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  apply ge_of_tendsto hlim
  have hp := b.scales.1
  filter_upwards [Ioc_mem_nhdsGT ht,Ioo_mem_nhdsGT (one_div_pos.mpr hp)] with s hs hs'
  have hl := hL s hs.1.le (by rw [mul_comm]; exact (lt_div_iff₀ hp).mp hs'.2)
  have hu := b.split_interior hR hs.1 hsl hi hl
  have hg := b.tail_growth hr hR hball hmin hz hs.1 (hi s hs.1.le)
  have hg' : (∫ x, tail c R x * b.A x s) - Z ≤ s * (C * exp (s*C)) * Z := by
    refine (sub_le_sub hg (le_refl Z)).trans ?_
    rw [← sub_one_mul]
    exact mul_le_mul_of_nonneg_right exp_tail hz'
  apply le_of_mul_le_mul_left _ hs.1
  refine (secant (F := fun s => ∫ x, b.A x s) hpos hc hs.1 hs.2).trans (hu.trans ?_)
  exact (add_le_add_left hg' _).trans (le_of_eq (by unfold S Z; ring))

/-- Full-domain instance of the perimeter hypotheses of the paper.
The control is on the integral of the slope, not its supremum. -/
structure FullData : Prop where
  epi : b.ClosedEpi
  positive : 0 < ∫ x, b.A x 0
  lower : ∃ M, ∀ y ∈ b.S, M ≤ b.base y + b.h y
  slope : Integrable b.slopeDensity
  bound : b.perimeter volume (surface E) ≤ b.P
  full : b.S = univ

theorem full_growth (h : b.FullData) :
    ∀ t, 0 ≤ t → (∫ x, b.A x t) ≤ (∫ x, b.A x 0) * exp (t*(b.scale*b.P)) := by
  intro t ht
  rcases ht.eq_or_lt with he|ht'
  · simp [← he]
  obtain ⟨M,hm⟩ := h.lower
  obtain ⟨c,r,H,hr,hball⟩ := b.inner_ball h.positive
  have hi := b.finite h.epi h.positive hm
  have hlim := (tail_vanish (hi 0 le_rfl) c).const_mul
    ((b.scale/r) * (Module.finrank ℝ E + 1 + (b.base c+H-M)))
  have hu : (∫ x, b.A x 0) * ((log (∫ x, b.A x t) - log (∫ x, b.A x 0))/t) ≤
      b.scale * ∫ x, b.slopeDensity x := by
    have hu := hlim.add_const (b.scale * ∫ x, b.slopeDensity x)
    rw [mul_zero,zero_add] at hu
    apply ge_of_tendsto hu
    exact Eventually.of_forall (fun n => b.ball_secant hr (by positivity : 0 < (n:ℝ)+1)
      hball hm h.positive ht' h.slope hi (by simp [h.full]))
  have hw : b.wall (surface E) = 0 := by simp [wall,h.full]
  have hp := h.bound
  rw [perimeter,hw,add_zero,div_le_iff₀ (show 0 < b.mass volume 0 0 from h.positive)] at hp
  have hs : (log (∫ x, b.A x t) - log (∫ x, b.A x 0))/t ≤ b.scale * b.P := by
    apply le_of_mul_le_mul_left _ h.positive
    exact hu.trans ((mul_le_mul_of_nonneg_left hp b.scales.1.le).trans
      (le_of_eq (by unfold mass A; ring)))
  have htpos := h.positive.trans_le (integral_mono (hi 0 le_rfl) (hi t ht)
    (fun x => b.grows x (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht))
  rw [← log_le_log_iff htpos (mul_pos h.positive (exp_pos _)),
    log_mul h.positive.ne' (exp_pos _).ne',log_exp]
  linarith only [(div_le_iff₀ ht').mp hs]

theorem full_geometry [CompleteSpace D] (h : b.FullData) :
    Reading.Geometry volume b.A b.U (b.scale*b.P) := by
  obtain ⟨M,hm⟩ := h.lower
  exact ⟨⟨mul_nonneg b.scales.1.le b.hp.le,b.scales.2.1⟩,b.measurable_slice h.epi le_rfl,
    b.nonneg,b.finite h.epi h.positive hm,b.grows,h.positive,b.full_growth h,
    b.measurable,b.dominates,b.witness⟩

end BPS.Blocks
