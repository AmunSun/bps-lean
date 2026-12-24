module

public import BPS.Centered
public import BPS.Mass

/-! The two restart bounds have different hypotheses. The centered argument
uses a second moment and gives the numerical bound for the reading edition. -/

public section

open MeasureTheory Set Real
namespace BPS.Trials

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A.3: keep the exact loss in acceptance, including the endpoint δ=1/(2C). -/
theorem sharp {δ C : ℝ} {p : Ω → ℝ} (hc : 0 < C) (hd : δ ≤ 1/(2*C))
    (ht : Rejection.TVle μ ν δ) (hp : Measurable p) (hw : ∀ x, p x ∈ Icc (0:ℝ) 1)
    (ha : 1/C ≤ ∫ x, p x ∂μ) (N : ℝ) :
    let b := ∫ x, p x ∂ν
    0 < b ∧ 1/b ≤ C/(1-C*δ) ∧ C/(1-C*δ) ≤ 2*C ∧
    HasSum (fun n : ℕ => (1-b)^n * N) (N/b) ∧
    ∀ A : Set Ω, MeasurableSet A →
      |(∫ x in A, p x ∂μ)/(∫ x, p x ∂μ) - (∫ x in A, p x ∂ν)/b| ≤ C*δ := by
  obtain ⟨hpos, _, herr⟩ := Rejection.accepted hc hd ht hp hw ha
  have hle : (∫ x, p x ∂ν) ≤ 1 := by
    simpa using integral_mono (Rejection.integrable01 (μ := ν) hp hw)
      (integrable_const (1:ℝ)) (fun x => (hw x).2)
  rw [le_div_iff₀ (by positivity : 0 < 2*C)] at hd
  have hden : 0 < 1-C*δ := by linarith
  have ht' := (abs_le.mp (Rejection.test ht hp hw)).2
  rw [div_le_iff₀ hc] at ha
  refine ⟨hpos, (div_le_div_iff₀ hpos hden).mpr ?_, (div_le_iff₀ hden).mpr ?_,
    Rejection.restart hpos hle N, herr⟩
  · linarith [mul_le_mul_of_nonneg_left ht' hc.le]
  · linarith [mul_le_mul_of_nonneg_left hd hc.le]

/-- The worst admissible margin for Proposition 4.1, rounded upwards. -/
theorem margin {C ξ : ℝ} (hc : 1 ≤ C) (hC : C ≤ 2*√(exp 1))
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 1/2) :
    C ≤ 3.298 ∧ ξ * √((C-1)/(C/4+(C-1)*ξ^2)) ≤ 0.641 := by
  have he : √(exp 1) ≤ 1.649 := by
    rw [sqrt_le_left (by norm_num)]
    linarith [exp_one_lt_d9]
  have h : C ≤ 3.298 := by linarith
  have hp : 0 ≤ C-1 := by linarith
  have hv : 0 < C/4+(C-1)*ξ^2 := by nlinarith
  refine ⟨h, le_of_sq_le_sq ?_ (by norm_num)⟩
  rw [mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hv]
  have hq := mul_le_mul_of_nonneg_left (show ξ^2 ≤ 1/4 by nlinarith) hp
  linarith

/-- Proposition 4.1, count part. L bounds the squared position error.
hdev is the centered change-of-measure estimate applied only to p.
The first-success and cost series use the same success probability b. -/
theorem centered {C ξ L a : ℝ} {p : Ω → ℝ}
    (hc : 1 ≤ C) (hC : C ≤ 2*√(exp 1)) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1/2)
    (hL : 0 ≤ L) (hsmall : L * (C/4+(C-1)*ξ^2) ≤ ξ^2)
    (hp : Measurable p) (hw : ∀ x, p x ∈ Icc (0:ℝ) 1)
    (ha : (∫ x, p x ∂μ) = a) (ha' : 1/C ≤ a)
    (hdev : ((∫ x, p x ∂ν) - a)^2 ≤ L * ((∫ x, p x^2 ∂μ) - a^2)) (N : ℝ) :
    let b := ∫ x, p x ∂ν
    let m := ξ * √((C-1)/(C/4+(C-1)*ξ^2))
    0 < b ∧ 1/b ≤ (1/a)/(1-m) ∧ (1/a)/(1-m) < 9.2 ∧
    HasSum (fun n : ℕ => (1-b)^n) (1/b) ∧
    HasSum (fun n : ℕ => (1-b)^n * N) (N/b) := by
  let V := C/4+(C-1)*ξ^2
  let b := ∫ x, p x ∂ν
  let m := ξ * √((C-1)/V)
  obtain ⟨hc', hm⟩ := margin hc hC hx hx'
  have hm' : 0 < 1-m := by change m ≤ 0.641 at hm; linarith
  have hcp : 0 < C := by linarith
  have hu : 0 ≤ C-1 := by linarith
  have hv : 0 < V := by unfold V; positivity
  have hap : 0 < a := (by positivity : 0 < 1/C).trans_le ha'
  have hca := (div_le_iff₀ hcp).mp ha'
  have hi : (∫ x, p x^2 ∂μ) ≤ a := by
    rw [← ha]
    have hi2 := Rejection.integrable01 (μ := μ) (hp.pow_const 2) (fun x => by
      exact ⟨sq_nonneg _, by nlinarith [(hw x).1, (hw x).2]⟩)
    exact integral_mono hi2 (Rejection.integrable01 hp hw)
      (fun x => by dsimp; nlinarith [(hw x).1, (hw x).2])
  have hvar : (∫ x, p x^2 ∂μ) - a^2 ≤ a^2*(C-1) := by
    linarith [mul_le_mul_of_nonneg_left hca hap.le]
  have hs : L * (C-1) ≤ m^2 := by
    unfold m
    rw [mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ hv]
    change L * V ≤ ξ^2 at hsmall
    linarith only [mul_le_mul_of_nonneg_right hsmall hu]
  have hl : a-b ≤ a*m := by
    apply le_of_sq_le_sq _ (by unfold m; positivity)
    rw [mul_pow, sub_sq_comm]
    unfold b
    linarith only [hdev, mul_le_mul_of_nonneg_left hvar hL,
      mul_le_mul_of_nonneg_left hs (sq_nonneg a)]
  have hlow : a*(1-m) ≤ b := by linarith
  have hb : 0 < b := (mul_pos hap hm').trans_le hlow
  have hle : b ≤ 1 := by
    simpa [b] using integral_mono (Rejection.integrable01 (μ := ν) hp hw)
      (integrable_const (1:ℝ)) (fun x => (hw x).2)
  refine ⟨hb, ?_, ?_, ?_, Rejection.restart hb hle N⟩
  · change 1/b ≤ (1/a)/(1-m)
    have hid : (1/a)/(1-m) = 1/(a*(1-m)) := by field_simp
    rw [hid]
    exact one_div_le_one_div_of_le (by positivity) hlow
  · have hinv : 1/a ≤ C := (div_le_iff₀ hap).mpr (by linarith)
    apply (div_lt_iff₀ hm').mpr
    change m ≤ 0.641 at hm
    linarith
  · simpa using Rejection.restart hb hle 1

end BPS.Trials
