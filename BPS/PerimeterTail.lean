module

public import BPS.Proposal
public import BPS.Surface

/-!
An integrable cutoff for the outer part of any dilation, without
boundedness of the domain, residual or its gradient.
-/

public section
open MeasureTheory Set Real Filter
open scoped Topology
namespace BPS.Perimeter

variable {E : Type*} [NormedAddCommGroup E]

@[expose] noncomputable def tail (c : E) (R : ℝ) (x : E) := min 1 (‖x-c‖ / R)

theorem tail_nonneg {R : ℝ} (hr : 0 < R) (c x : E) : 0 ≤ tail c R x := by
  unfold tail
  positivity

theorem tail_shift [NormedSpace ℝ E] {k : ℝ} (hk : 0 ≤ k) (R : ℝ) (c x : E) :
    tail c R x ≤ (1+k) * tail c R ((1+k)⁻¹ • (x+k • c)) := by
  have ha : 0 < 1+k := by positivity
  have he : (1+k)⁻¹ • (x+k • c) - c = (1+k)⁻¹ • (x-c) := by
    apply smul_right_injective E ha.ne'
    dsimp only
    rw [smul_sub,smul_inv_smul₀ ha.ne',smul_inv_smul₀ ha.ne']
    module
  unfold tail
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
    mul_min_of_nonneg _ _ ha.le,mul_one,← mul_div_assoc,mul_inv_cancel_left₀ ha.ne']
  exact min_le_min_right _ (by linarith)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem tail_integrable {f : E → ℝ} (hi : Integrable f μ)
    {R : ℝ} (hr : 0 < R) (c : E) :
    Integrable (fun x => tail c R x * f x) μ := by
  have hm : Measurable (tail c R) := by unfold tail; fun_prop
  apply hi.mono (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  refine ae_of_all _ fun x => ?_
  rw [Pi.mul_apply,norm_mul, Real.norm_eq_abs,abs_of_nonneg (tail_nonneg hr c x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

theorem tail_vanish {f : E → ℝ} (hi : Integrable f μ) (c : E) :
    Tendsto (fun n : ℕ => ∫ x, tail c (n+1) x * f x ∂μ) atTop (𝓝 0) := by
  suffices Tendsto (fun n : ℕ => ∫ x, tail c (n+1) x * f x ∂μ)
      atTop (𝓝 (∫ _x : E, (0:ℝ) ∂μ)) by simpa using this
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (tail_integrable hi (by positivity : (0:ℝ) < n+1) c).aestronglyMeasurable)
    hi.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (tail_nonneg (by positivity) c x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  have ht : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hu := tendsto_const_nhds.div_atTop (a := ‖x-c‖) ht
  simpa [tail] using ((tendsto_const_nhds (x := (1:ℝ))).min hu).mul_const (f x)

end BPS.Perimeter

namespace BPS.Blocks
open BPS.Perimeter

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

theorem tail_growth {c : E} {r H M R t : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hball : ∀ w, ‖w-c‖ ≤ r → w ∈ b.S ∧ b.h w ≤ H)
    (hmin : ∀ y ∈ b.S, M ≤ b.base y + b.h y)
    (hz : 0 < ∫ x, b.A x 0) (ht : 0 < t)
    (hi : Integrable (fun x => b.A x t)) :
    (∫ x, tail c R x * b.A x t) ≤
      exp (t * ((b.scale/r) * (Module.finrank ℝ E + 1 + (b.base c+H-M)))) *
      ∫ x, tail c R x * b.A x 0 := by
  let k := b.scale*t/r
  let d := Module.finrank ℝ E
  let Y := fun x => (1+k)⁻¹ • (x+k • c)
  let g := b.base c + H - M
  let F := fun x => tail c R x * b.A x 0
  have hs := b.scales.1
  have hk : 0 < k := by unfold k; positivity
  have hkr : k*r = b.scale*t := div_mul_cancel₀ _ hr.ne'
  have hj (f : E → ℝ) : (∫ x, f (Y x)) = (1+k)^d * ∫ x, f x := by
    have h := integral_add_right_eq_self (μ := volume) (fun x => f ((1+k)⁻¹ • x)) (k • c)
    rw [Measure.integral_comp_inv_smul_of_nonneg volume f
      (by positivity : 0 ≤ 1+k),smul_eq_mul] at h
    exact h
  have hf : Integrable (fun x => b.A (Y x) 0) := Integrable.of_integral_ne_zero
    ((hj (fun x => b.A x 0)).trans_ne (mul_pos (by positivity) hz).ne')
  have hm : Measurable (fun x => tail c R (Y x)) := by unfold tail Y; fun_prop
  have hf' : Integrable (fun x => F (Y x)) := by
    apply hf.mono (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    refine ae_of_all _ fun x => ?_
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (tail_nonneg hR _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  have hu : (∫ x, tail c R x * b.A x t) ≤
      ∫ x, ((1+k)*exp (k*g)) * F (Y x) := by
    refine integral_mono (tail_integrable hi hR c) (hf'.const_mul _) ?_
    intro x
    have h : b.A x t ≤ exp (k*g) * b.A (Y x) 0 := by
      apply csSup_le (show (b.levels 0 x t).Nonempty from ⟨0,Or.inl rfl⟩)
      rintro y (rfl|⟨z,hz',w,hw,hc,rfl⟩)
      · exact mul_nonneg (exp_pos _).le (b.nonneg _ _ le_rfl)
      rw [zero_mul,exp_zero,one_mul]
      apply b.pullback hball hmin hk hz'
      rw [hkr]
      exact le_of_sq_le_sq (by linarith [sq_nonneg w]) (by positivity)
    refine (mul_le_mul (tail_shift hk.le R c x) h (b.nonneg x t ht.le)
      (mul_nonneg (by positivity) (tail_nonneg hR c _))).trans (le_of_eq ?_)
    unfold F Y
    ring
  have hd : (1+k)^d ≤ exp (d*k) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp k]) d
  rw [integral_const_mul,hj F,← mul_assoc] at hu
  have hp : 0 ≤ ∫ x, F x := integral_nonneg (fun x =>
    mul_nonneg (tail_nonneg hR c x) (b.nonneg x _ le_rfl))
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ hp)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (show 1+k ≤ exp k by linarith [add_one_le_exp k]) (exp_pos (k*g)).le) hd
    (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  unfold k d g
  exact le_of_eq (by ring)

end BPS.Blocks
