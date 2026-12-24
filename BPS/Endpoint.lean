module

public import BPS.Trials
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Algebra.QuadraticDiscriminant

/-! From the actual Radon–Nikodym derivative to the two centered tests of §4.1. -/

public section

open MeasureTheory Set Real
namespace BPS.Endpoint

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Squared position error. The finiteness and absolute continuity hypotheses are
kept separate: the real-valued integral alone does not certify finiteness. -/
@[expose] noncomputable def error (ν μ : Measure Ω) (x : Ω) : ℝ := (ν.rnDeriv μ x).toReal - 1

theorem deviation {w : Ω → ℝ} (h : ν ≪ μ)
    (he : Integrable (fun x => error ν μ x ^ 2) μ)
    (hi : Integrable w μ) (hj : Integrable w ν)
    (hw : Integrable (fun x => w x ^ 2) μ) :
    ((∫ x, w x ∂ν) - ∫ x, w x ∂μ)^2 ≤
      (∫ x, error ν μ x ^ 2 ∂μ) * ((∫ x, w x ^ 2 ∂μ) - (∫ x, w x ∂μ)^2) := by
  let m := ∫ x, w x ∂μ
  let f := fun x => w x - m
  have fi : Integrable f μ := hi.sub (integrable_const m)
  have fj : Integrable f ν := hj.sub (integrable_const m)
  have hf : Integrable (fun x => f x ^ 2) μ := by
    simp only [f, sub_sq]
    exact (hw.sub ((hi.const_mul 2).mul_const m)).add (integrable_const _)
  have hv : (∫ x, f x ^ 2 ∂μ) = (∫ x, w x ^ 2 ∂μ) - m^2 := by
    simp only [f, sub_sq]
    erw [integral_add (hw.sub ((hi.const_mul 2).mul_const m)) (integrable_const (m^2)),
      integral_sub hw ((hi.const_mul 2).mul_const m), integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    unfold m
    ring
  have hi' := (integrable_toReal_rnDeriv_mul_iff h).mpr fj
  have hg : Integrable (fun x => error ν μ x * f x) μ := by
    simp only [error, sub_mul, one_mul]
    exact hi'.sub fi
  have hz : (∫ x, error ν μ x * f x ∂μ) = (∫ x, w x ∂ν) - m := by
    simp only [error, sub_mul, one_mul]
    rw [integral_sub hi' fi, integral_toReal_rnDeriv_mul h]
    unfold f
    rw [integral_sub hj (integrable_const _), integral_sub hi (integrable_const _)]
    simp [m]
  have hd : discrim (∫ x, error ν μ x ^ 2 ∂μ)
      (2 * (∫ x, error ν μ x * f x ∂μ)) (∫ x, f x ^ 2 ∂μ) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have hn : 0 ≤ ∫ x, (t*t)*error ν μ x ^ 2 + (2*t)*(error ν μ x * f x) + f x ^ 2 ∂μ :=
      integral_nonneg (fun x => by dsimp; linarith only [sq_nonneg (t * error ν μ x + f x)])
    erw [integral_add ((he.const_mul (t*t)).add (hg.const_mul (2*t))) hf,
      integral_add (he.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul] at hn
    linarith only [hn]
  rw [hz, hv] at hd
  unfold discrim at hd
  unfold m at hd
  linarith only [hd]

/-- One side of the TV bound, using the shifted test p(1_A − π(A) − ξ).
The sign of the test is not assumed, and its integrability follows from 0 ≤ p ≤ 1. -/
theorem upper {p : Ω → ℝ} {a C ξ : ℝ} {A : Set Ω} {u : ℝ}
    (h : ν ≪ μ) (he : Integrable (fun x => error ν μ x ^ 2) μ)
    (hc : 1 ≤ C) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1/2)
    (hsmall : (∫ x, error ν μ x ^ 2 ∂μ) * (C/4+(C-1)*ξ^2) ≤ ξ^2)
    (hp : Measurable p) (hw : ∀ x, p x ∈ Icc (0:ℝ) 1)
    (ha : (∫ x, p x ∂μ) = a) (ha' : 1/C ≤ a)
    (hA : MeasurableSet A) (hu : u ∈ Icc (0:ℝ) 1)
    (hid : (∫ x in A, p x ∂μ) = a*u) :
    (∫ x in A, p x ∂ν) ≤ (u+ξ) * (∫ x, p x ∂ν) := by
  let I := A.indicator (fun _ => (1:ℝ))
  let w := fun x => p x * (I x - u - ξ)
  have hI : Measurable I := measurable_const.indicator hA
  have hI' (x) : I x = 0 ∨ I x = 1 := by by_cases ht : x ∈ A <;> simp [I, ht]
  have wmeas : Measurable w := hp.mul ((hI.sub measurable_const).sub measurable_const)
  have hbound (x) : |w x| ≤ 2 := by
    dsimp [w]
    rw [abs_mul, abs_of_nonneg (hw x).1]
    have hh : |I x - u - ξ| ≤ 2 := by
      rcases hI' x with h0|h1 <;> rw [abs_le] <;> constructor <;> linarith [hu.1, hu.2]
    exact (mul_le_mul (hw x).2 hh (abs_nonneg _) zero_le_one).trans (by norm_num)
  have wi (ρ : Measure Ω) [IsProbabilityMeasure ρ] : Integrable w ρ :=
    (integrable_const (2:ℝ)).mono' wmeas.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbound x)
  have w2 : Integrable (fun x => w x ^ 2) μ := by
    refine (integrable_const (4:ℝ)).mono' (wmeas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hbound x, sq_abs (w x), abs_nonneg (w x)]
  have hind : (fun x => p x * I x) = A.indicator p := by
    funext x
    by_cases ht : x ∈ A <;> simp [I, ht]
  have mean (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      (∫ x, w x ∂ρ) = (∫ x in A, p x ∂ρ) - (u+ξ)*(∫ x, p x ∂ρ) := by
    have hf : w = fun x => A.indicator p x - (u+ξ) * p x := by
      funext x
      rw [← hind]
      dsimp [w]
      ring
    have hi := Rejection.integrable01 (μ := ρ) hp hw
    rw [hf, integral_sub (hi.indicator hA) (hi.const_mul _), integral_indicator hA, integral_const_mul]
  have hw0 : (∫ x, w x ∂μ) = -a*ξ := by rw [mean, ha, hid]; ring
  have hi := Rejection.integrable01 (μ := μ) hp hw
  have hw2 : (∫ x, w x ^ 2 ∂μ) ≤ a*(1/4+ξ^2) :=
    Centered.second_moment (I := I) hw (fun x => by rcases hI' x with ht|ht <;> simp [ht])
      hi (by rw [hind]; exact hi.indicator hA) w2 ha (by rw [hind, integral_indicator hA, hid])
  have hcp : 0 < C := by linarith
  have hap : 0 < a := (by positivity : 0 < 1/C).trans_le ha'
  have hac := mul_le_mul_of_nonneg_left ((div_le_iff₀ hcp).mp ha') hap.le
  have hv : (∫ x, w x ^ 2 ∂μ) - (-a*ξ)^2 ≤ a^2*(C/4+(C-1)*ξ^2) := by
    linarith only [hw2, mul_le_mul_of_nonneg_right hac (show 0 ≤ 1/4+ξ^2 by positivity)]
  have hl := deviation h he (wi μ) (wi ν) w2
  rw [hw0] at hl
  have h0 := integral_nonneg (μ := μ) fun x => sq_nonneg (error ν μ x)
  have hsq : ((∫ x, w x ∂ν) - -a*ξ)^2 ≤ (a*ξ)^2 := by
    linarith only [hl, mul_le_mul_of_nonneg_left hv h0,
      mul_le_mul_of_nonneg_left hsmall (sq_nonneg a)]
  have hs := le_of_sq_le_sq hsq (by positivity)
  rw [mean] at hs
  linarith only [hs]

/-- Both conclusions of the centered argument, with an arbitrary target law.
The input is a squared density error budget, not a bound on any acceptance test. -/
theorem accepted {p : Ω → ℝ} {C ξ : ℝ} {π₀ : Measure Ω} [IsProbabilityMeasure π₀]
    (h : ν ≪ μ) (he : Integrable (fun x => error ν μ x ^ 2) μ)
    (hc : 1 ≤ C) (hC : C ≤ 2*√(exp 1)) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1/2)
    (hsmall : (∫ x, error ν μ x ^ 2 ∂μ) * (C/4+(C-1)*ξ^2) ≤ ξ^2)
    (hp : Measurable p) (hw : ∀ x, p x ∈ Icc (0:ℝ) 1)
    (ha : 1/C ≤ ∫ x, p x ∂μ)
    (hid : ∀ A : Set Ω, MeasurableSet A →
      (∫ x in A, p x ∂μ) = (∫ x, p x ∂μ) * π₀.real A) :
    let b := ∫ x, p x ∂ν
    0 < b ∧ 1/b < 9.2 ∧ ∀ A : Set Ω, MeasurableSet A →
      |(∫ x in A, p x ∂ν)/b - π₀.real A| ≤ ξ := by
  have hi := Rejection.integrable01 (μ := μ) hp hw
  have hj := Rejection.integrable01 (μ := ν) hp hw
  have hi2 : Integrable (fun x => p x ^ 2) μ :=
    Rejection.integrable01 (hp.pow_const 2)
      (fun x => ⟨sq_nonneg _, by nlinarith [(hw x).1, (hw x).2]⟩)
  have hdev := deviation h he hi hj hi2
  obtain ⟨hb, ht, ht', _⟩ := Trials.centered hc hC hx hx'
    (integral_nonneg fun x => sq_nonneg (error ν μ x)) hsmall hp hw rfl ha hdev 1
  refine ⟨hb, ht.trans_lt ht', ?_⟩
  have side (A : Set Ω) (hA : MeasurableSet A) :=
    upper h he hc hx hx' hsmall hp hw rfl ha hA
      (show π₀.real A ∈ Icc (0:ℝ) 1 from
        ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩)
      (hid A hA)
  intro A hA
  have hneg := side Aᶜ hA.compl
  rw [probReal_compl_eq_one_sub hA] at hneg
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hb, div_le_iff₀ hb]
  constructor
  · linarith only [hneg, integral_add_compl hA hj]
  · linarith only [side A hA]

theorem square_integrable (ha : ν ≪ μ)
    (hi : Integrable (fun x => (ν.rnDeriv μ x).toReal) ν) :
    Integrable (fun x => error ν μ x ^ 2) μ := by
  have hs := (integrable_toReal_rnDeriv_mul_iff ha).mpr hi
  have hr : Integrable (fun x => (ν.rnDeriv μ x).toReal) μ :=
    by simpa using (integrable_toReal_rnDeriv_mul_iff ha).mpr (integrable_const (1:ℝ))
  simp only [error,sub_sq]
  simp only [sq]
  exact (hs.sub ((hr.const_mul 2).mul_const 1)).add (integrable_const _)

end BPS.Endpoint
