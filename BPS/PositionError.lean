module

public import BPS.PositionEnergy

/-! An integrated estimate for the commutator between drift and convolution. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open SecondOrder Weighted Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology
variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {k f : E → ℝ}


@[expose] noncomputable def squareCost (f : E → ℝ) (x : E) := f x ^ 2 * exp (b.V x)

omit [CompleteSpace D] in
theorem smear_pos (h : ∀ y, 0 ≤ k y) (x : E) :
    0 ≤ smear (b.squareCost f) k x :=
  integral_nonneg (fun y => mul_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le) (h (x-y)))

omit [CompleteSpace D] in
theorem smear_jensen {A : E → ℝ} {R : ℝ} (hk : SecondOrder.Test k) (hn : ∀ y, 0 ≤ k y)
    (hm : (∫ y, k y) = 1) (hf : Integrable (b.squareCost f)) (x : E)
    (ha : Integrable (fun y => A y * k (x-y)))
    (hb : ∀ y, k (x-y) ≠ 0 → A y^2 * exp (b.V x) ≤ R * b.squareCost f y) :
    (∫ y, A y * k (x-y))^2 * exp (b.V x) ≤ R * smear (b.squareCost f) k x := by
  let m := ∫ y, A y * k (x-y)
  let c := exp (b.V x)
  have h₀ : Integrable (fun y => k (x-y)) := hk.int.comp_sub_left x
  have hi := smear_int hf.locallyIntegrable hk x
  have hv := integral_mono (((ha.const_mul (2*m)).sub (h₀.const_mul (m^2))).const_mul c)
    (hi.const_mul R) (by
      intro y
      change c*(2*m*(A y*k (x-y))-m^2*k (x-y)) ≤ R * (b.squareCost f y * k (x-y))
      by_cases he : k (x-y) = 0
      · simp [he]
      have ht : c*(2*m*A y - m^2) ≤ R * b.squareCost f y := by
        have hc : 0 ≤ c := (exp_pos _).le
        unfold c at *
        linarith only [hb y he,mul_nonneg hc (sq_nonneg (A y-m))]
      linarith only [mul_le_mul_of_nonneg_right ht (hn (x-y))])

  simp only [Pi.sub_apply] at hv
  erw [integral_const_mul,integral_sub (ha.const_mul _) (h₀.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub_left_eq_self,hm,
    integral_const_mul] at hv
  change m^2 * c ≤ R * ∫ y, b.squareCost f y * k (x-y)
  change c*(2*m*m-m^2*1) ≤ _ at hv
  linarith only [hv]

omit [MeasurableSpace E] [BorelSpace E] in
theorem component_diff (v : E) (hv : ‖v‖ = 1) (x y : E) :
    |b.component v y - b.component v x| ≤ b.β * dist x y := by
  rw [component,component,← inner_sub_right,dist_comm,dist_eq_norm]
  refine (abs_real_inner_le_norm v _).trans ?_
  rw [hv,one_mul]
  exact b.smooth.2 _ _

theorem smear_error {χ : E → ℝ} (hf : LocallyIntegrable f) (hk : SecondOrder.Test k)
    (v x : E) :
    let A := fun y => f y * (χ x * (b.component v y - b.component v x) - 2 * part v χ x)
    Integrable (fun y => A y * k (x-y)) ∧
    (∫ y, A y * k (x-y)) =
      χ x * (b.current f k v x - (part v (smear f k) x + smear f k x * b.component v x)) -
        2 * part v χ x * smear f k x := by
  have hi := smear_int (b.component_int hf v) hk x
  have hj := smear_int hf hk x
  have he (y) : f y * (χ x * (b.component v y - b.component v x) - 2 * part v χ x) * k (x-y) =
      χ x * (f y * b.component v y * k (x-y)) -
      (χ x * b.component v x + 2 * part v χ x) * (f y * k (x-y)) := by ring
  dsimp only
  simp_rw [he]
  refine ⟨(hi.const_mul _).sub (hj.const_mul _),?_⟩
  rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  rw [current,Pi.add_apply]
  unfold smear
  simp only [convolution_def,lsmul_apply,smul_eq_mul]
  ring

variable {χ : E → ℝ}

theorem smear_control {C δ : ℝ} (hf : LocallyIntegrable f) (hi : Integrable (b.squareCost f))
    (hk : SecondOrder.Test k) (hn : ∀ y, 0 ≤ k y) (hm : (∫ y, k y) = 1)
    (hc : SecondOrder.Test χ) (hu : ∀ x, |χ x| ≤ 1)
    (v : E) (hv : ‖v‖ = 1) (hg : ∀ x, |part v χ x| ≤ C*δ) (x : E)
    (hnear : x ∈ tsupport χ → ∀ y, k (x-y) ≠ 0 → dist x y ≤ δ ∧ b.V x ≤ b.V y + 1) :
    -(part v (b.probeWeight (smear f k) χ) x * b.current f k v x) ≤
      ((b.β*δ+2*(C*δ))^2 * exp 1) * smear (b.squareCost f) k x := by
  by_cases h : x ∈ tsupport χ
  case neg =>
    rw [b.probe_part (smear_smooth hf hk) hc,image_eq_zero_of_notMem_tsupport h]
    have := b.smear_pos (f := f) hn x
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,mul_zero,
      add_zero,neg_zero]
    positivity
  let A := fun y => f y * (χ x * (b.component v y - b.component v x) - 2 * part v χ x)
  obtain ⟨ha,he⟩ := b.smear_error (χ := χ) hf hk v x

  have hb (y) (hy : k (x-y) ≠ 0) :
      A y^2 * exp (b.V x) ≤ ((b.β*δ+2*(C*δ))^2 * exp 1) * b.squareCost f y := by
    obtain ⟨hd,hw⟩ := hnear h y hy
    have hl := (b.component_diff v hv x y).trans (mul_le_mul_of_nonneg_left hd b.beta_pos.le)
    have h₁ : |χ x * (b.component v y - b.component v x) - 2 * part v χ x| ≤ b.β*δ+2*(C*δ) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hu x)).trans hl
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hg x) (by norm_num)
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at h₂
    have h₃ := exp_le_exp.mpr hw
    rw [exp_add] at h₃
    unfold A squareCost
    rw [mul_pow]
    calc
      _ ≤ (f y)^2 * (b.β*δ+2*(C*δ))^2 * (exp (b.V y)*exp 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)) h₃ (exp_pos _).le (by positivity)
      _ = _ := by ring
  have hq := b.smear_jensen hk hn hm hi x ha hb
  rw [he] at hq
  rw [b.probe_part (smear_smooth hf hk) hc]
  let r := b.current f k v x - (part v (smear f k) x + smear f k x * b.component v x)
  have hs := probe_scalar (χ x) (part v χ x) (smear f k x) (b.current f k v x) r
  refine le_trans ?_ hq
  unfold r at hs
  linarith only [mul_le_mul_of_nonneg_right hs (exp_pos (b.V x)).le,
    mul_nonneg (sq_nonneg (χ x * (b.current f k v x - (part v (smear f k) x +
      smear f k x * b.component v x)) - 2 * part v χ x * smear f k x)) (exp_pos (b.V x)).le]

theorem smear_estimate {C δ : ℝ} (hf : LocallyIntegrable f) (hi : Integrable (b.squareCost f))
    (hk : SecondOrder.Test k) (hn : ∀ y, 0 ≤ k y) (hm : (∫ y, k y) = 1)
    (hc : SecondOrder.Test χ) (hu : ∀ x, |χ x| ≤ 1)
    (hg : ∀ v : E, ‖v‖ = 1 → ∀ x, |part v χ x| ≤ C*δ)
    (hnear : ∀ x ∈ tsupport χ, ∀ y, k (x-y) ≠ 0 → dist x y ≤ δ ∧ b.V x ≤ b.V y + 1)
    (ho : ∀ g, SecondOrder.Test g → (∫ y, f y * (g y + b.positionL e g y)) = 0) :
    (∫ x, b.probeWeight (smear f k) χ x * smear f k x) ≤
      Fintype.card ι * (((b.β*δ+2*(C*δ))^2 * exp 1) * ∫ x, b.squareCost f x) := by
  let M := ((b.β*δ+2*(C*δ))^2 * exp 1)
  have h := b.probe_energy e (smear_smooth hf hk) hc
    (fun i => b.current_smooth hf hk (e i)) (b.smear_equation e hf hk ho)
    ((hi.integrable_convolution (lsmul ℝ ℝ) hk.int).const_mul M)
    (fun i x => b.smear_control hf hi hk hn hm hc hu (e i) (e.orthonormal.norm_eq_one _)
      (hg _ (e.orthonormal.norm_eq_one _)) x (hnear x))
  rw [integral_const_mul,integral_convolution _ hi hk.int,hm,lsmul_apply,smul_eq_mul,mul_one] at h
  exact h

end BPS.Blocks
