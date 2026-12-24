module

public import BPS.Horizon
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Convert the process estimates in §4.2 to an actual cost scale. -/

public section
open Real Set MeasureTheory
open BPS.Parity
namespace BPS.Flight

@[expose] noncomputable def refresh (d a : ℝ) := (transport d + rate d)*√a
@[expose] noncomputable def moment (d M : ℝ) := log (cap*(1+M)) + d*log 2

theorem endpoints {d M ε a β T : ℝ} (hd : 1 ≤ d) (hm : 0 ≤ M)
    (he : 0 < ε) (he' : ε < 1) (ha : 0 < a) (hβ : a ≤ β)
    (ht : √(d/a)*logFactor M ε ≤ T) :
    1 ≤ T*√(β*d) ∧ moment d M ≤ 4*(T*√(β*d)) ∧
    0 ≤ refresh d a ∧ refresh d a ≤ 5*√(β*d) := by
  have hdp : 0 < d := by linarith
  have hbp : 0 < β := ha.trans_le hβ
  have hl := log_lower hm he he'
  have hL : 0 ≤ logFactor M ε := by linarith
  have hd' : d*logFactor M ε ≤ T*√(β*d) := by
    have h : d ≤ √(d/a)*√(β*d) := by
      rw [← sqrt_mul (by positivity), le_sqrt hdp.le (by positivity),
        div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith only [mul_le_mul_of_nonneg_left hβ (sq_nonneg d)]
    linarith only [mul_le_mul_of_nonneg_right ht (sqrt_nonneg (β*d)),
      mul_le_mul_of_nonneg_right h hL]
  have hc := cap_bounds
  have hp : 0 < cap := by linarith [hc.1]
  have hlog : log (cap*(1+M)) ≤ 3*logFactor M ε := by
    have hlo : 1+M ≤ (1+M)/ε := (le_div_iff₀ he).mpr (by nlinarith)
    rw [log_mul hp.ne' (by positivity)]
    unfold logFactor at *
    linarith [log_le_log (by positivity) hlo, log_le_sub_one_of_pos hp, hc.2]
  have h1 := one_le_mul_of_one_le_of_one_le hd hl
  refine ⟨h1.trans hd', ?_, ?_, ?_⟩
  · unfold moment
    linarith only [hd', hlog, mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 2)) hdp.le, mul_le_mul_of_nonneg_left hl hdp.le,
      mul_le_mul_of_nonneg_right hd hL]
  · have hr := (parameters hd).1
    unfold refresh transport
    positivity
  · have h1' : 1 ≤ √d := by rw [le_sqrt (by norm_num) hdp.le]; linarith
    have h2 : √(2:ℝ) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have h3 : transport d + rate d ≤ 5*√d := by
      unfold transport
      nlinarith [(parameters hd).2.1, mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1+√d by positivity)]
    unfold refresh
    rw [sqrt_mul hbp.le]
    linarith only [mul_le_mul h3 (sqrt_le_sqrt hβ) (sqrt_nonneg _) (by positivity)]

/-- A compensated second moment with explicit endpoint terms on the longer
interval. q and q₂ denote the first and second moments of the true bounce rate.
The rejected-candidate estimate is before replacing ρ and the mean speed. -/
structure Inputs (d a β T T₀ c N : ℝ) where
  q : ℝ → ℝ
  q₂ : ℝ → ℝ
  initial : ℝ
  terminal : ℝ
  rejected : ℝ
  ρ : ℝ
  speed : ℝ
  first : IntegrableOn q (Ioc 0 T₀)
  second : IntegrableOn q₂ (Ioc 0 T₀)
  nonneg : ∀ t ∈ Ioc 0 T₀, 0 ≤ q t
  jensen : ∀ t ∈ Ioc 0 T₀, q t ^ 2 ≤ q₂ t
  compensation : 2*(∫ t in Ioc 0 T₀, q₂ t) ≤ β*d*T₀ + refresh d a*initial + |terminal|
  curvature : ρ ≤ β
  gaussian : speed ≤ √d
  resets : rejected ≤ T*√(2*ρ/π)*speed
  accounting : N ≤ c*(1 + refresh d a*T + (∫ t in Ioc 0 T, q t) + rejected)

/-- Bounds on both endpoint contributions at the comparison scale. -/
theorem contributions {d M ε a β T₀ I J : ℝ} (hd : 1 ≤ d) (hm : 0 ≤ M)
    (he : 0 < ε) (he' : ε < 1) (ha : 0 < a) (hβ : a ≤ β)
    (ht : √(d/a)*logFactor M ε ≤ T₀) (hT : 0 ≤ T₀)
    (energy : I ≤ 2*moment d M) (slope : |J| ≤ 2*√(β*d*moment d M)) :
    refresh d a * I ≤ 40*(√(β*d))^2*T₀ ∧ |J| ≤ 4*(√(β*d))^2*T₀ := by
  let B := √(β*d)
  have hdp : 0 < d := by linarith
  have hbp : 0 < β := ha.trans_le hβ
  have hb : 0 < B := by unfold B; positivity
  have hsq : B^2 = β*d := sq_sqrt (by positivity)
  obtain ⟨h1,hmom,hr,hr'⟩ := endpoints hd hm he he' ha hβ ht
  change 1 ≤ T₀*B at h1
  change moment d M ≤ 4*(T₀*B) at hmom
  change refresh d a ≤ 5*B at hr'
  have he0 : refresh d a * I ≤ 40*B^2*T₀ := by
    have hb0 : I ≤ 8*(T₀*B) := by linarith only [hmom,energy]
    linarith only [mul_le_mul_of_nonneg_left hb0 hr,
      mul_le_mul_of_nonneg_right hr' (show 0 ≤ T₀*B by positivity)]
  have he1 : |J| ≤ 4*B^2*T₀ := by
    have hh : √(β*d*moment d M) ≤ 2*B^2*T₀ := by
      rw [sqrt_le_left (by positivity), ← hsq]
      have hu : moment d M ≤ 4*(T₀*B)^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg B)]
    linarith only [hh,slope]
  exact ⟨he0,he1⟩

/-- The one-trial bound, including the endpoint test. It holds for zero
actual duration; the longer interval is used only to bound true bounces. -/
theorem queries {d M ε a β T T₀ c N : ℝ} (hd : 1 ≤ d) (hm : 0 ≤ M)
    (he : 0 < ε) (he' : ε < 1) (ha : 0 < a) (hβ : a ≤ β) (hc : 0 ≤ c)
    (ht : √(d/a)*logFactor M ε ≤ T₀) (hT : 0 ≤ T) (hT' : T ≤ T₀)
    (h : Inputs d a β T T₀ c N)
    (energy : h.initial ≤ 2*moment d M) (slope : |h.terminal| ≤ 2*√(β*d*moment d M)) :
    N ≤ c*(1+T₀*(11*√(β*d))) := by
  let B := √(β*d)
  have hdp : 0 < d := by linarith
  have hbp : 0 < β := ha.trans_le hβ
  have hb : 0 < B := by unfold B; positivity
  have hsq : B^2 = β*d := sq_sqrt (by positivity)
  have ht0 := hT.trans hT'
  have hr' := (endpoints hd hm he he' ha hβ ht).2.2.2
  change refresh d a ≤ 5*B at hr'
  obtain ⟨he0,he1⟩ := contributions hd hm he he' ha hβ ht ht0 energy slope
  change refresh d a * h.initial ≤ 40*B^2*T₀ at he0
  change |h.terminal| ≤ 4*B^2*T₀ at he1
  have hq : 2*(∫ t in Ioc 0 T₀, h.q₂ t) ≤ 45*B^2*T₀ := by
    have hco := h.compensation
    rw [← hsq] at hco
    linarith only [hco, he0, he1]
  have htrue : (∫ t in Ioc 0 T, h.q t) ≤ 5*T₀*B := by
    have hle := setIntegral_mono_set h.first
      (show 0 ≤ᵐ[volume.restrict (Ioc 0 T₀)] h.q from by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
        exact h.nonneg t ht')
      (show Ioc 0 T ≤ᵐ[volume] Ioc 0 T₀ from Filter.Eventually.of_forall
        (fun _ ht' => ⟨ht'.1, ht'.2.trans hT'⟩))
    apply hle.trans
    have hint : IntegrableOn (fun _ : ℝ => 25*B^2) (Ioc 0 T₀) :=
      integrableOn_const (by simp)
    have hy : (∫ t in Ioc 0 T₀, (10*B)*h.q t) ≤ ∫ t in Ioc 0 T₀, h.q₂ t + 25*B^2 := by
      apply setIntegral_mono_on (h.first.const_mul _) (h.second.add hint) measurableSet_Ioc
      intro t ht'
      change 10*B*h.q t ≤ h.q₂ t + 25*B^2
      linarith only [sq_nonneg (h.q t-5*B), h.jensen t ht']
    rw [integral_const_mul, integral_add h.second hint, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioc_of_le ht0, sub_zero] at hy
    apply le_of_mul_le_mul_left _ hb
    linarith only [hy,hq,mul_nonneg (sq_nonneg B) ht0]
  have hrj : h.rejected ≤ T₀*B := by
    have hsq' : √(2*h.ρ/π) ≤ √β := sqrt_le_sqrt
      ((div_le_iff₀ pi_pos).mpr (by nlinarith [pi_gt_three,h.curvature]))
    have hh := mul_le_mul hT' hsq' (sqrt_nonneg _) ht0
    apply h.resets.trans
    apply (mul_le_mul_of_nonneg_left h.gaussian (by positivity)).trans
    unfold B
    rw [sqrt_mul hbp.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (sqrt_nonneg _)
  apply h.accounting.trans
  apply mul_le_mul_of_nonneg_left _ hc
  change _ ≤ 1+T₀*(11*B)
  linarith only [htrue,hrj,mul_le_mul hr' hT' hT (by positivity)]

end BPS.Flight
