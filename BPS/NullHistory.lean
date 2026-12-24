module

public import BPS.GeneralRate

/-! Summing the null histories on a fixed straight portion of a trajectory.
Time is measured backwards from the next genuine event or censorship. The
waiting law may change after each rejected proposal. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

namespace BPS.GeneralRate

/-- K h is the waiting law of the excess clock with h units left until
the next genuine event. A clock beyond h can be represented by h+1. -/
structure Excess (K : ℝ → Measure ℝ) (δ : ℝ → ℝ → ℝ) (σ T : ℝ) : Prop where
  prob : ∀ h ∈ Icc 0 T, IsProbabilityMeasure (K h)
  integrable : ∀ h ∈ Icc 0 T, IntervalIntegrable (δ h) volume 0 h
  upper : ∀ h ∈ Icc 0 T, ∀ u ∈ Icc 0 h, 0 ≤ δ h u ∧ δ h u ≤ σ*u
  tail : ∀ h ∈ Icc 0 T, ∀ u ∈ Icc 0 h,
    (K h).real (Ioi u) = exp (-(∫ z in (0:ℝ)..u, δ h z))

variable {K : ℝ → Measure ℝ} {δ : ℝ → ℝ → ℝ} {σ T : ℝ}

/-- The probability of completion with fewer than n rejected proposals. -/
noncomputable def finish (K : ℝ → Measure ℝ) : ℕ → ℝ → ℝ≥0∞
  | 0, _ => 0
  | n+1, h => K h (Ioo 0 h)ᶜ + ∫⁻ z in Ioo 0 h, finish K n (h-z) ∂K h

theorem Excess.floor (p : Excess K δ σ T)
    {h u : ℝ} (hh : h ∈ Icc 0 T) (hu : u ∈ Icc 0 h) :
    exp (-(σ*u^2/2)) ≤ (K h).real (Ioi u) := by
  rw [p.tail h hh u hu,exp_le_exp,neg_le_neg_iff]
  have he : (∫ z in (0:ℝ)..u, σ*z) = σ*u^2/2 := by
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  rw [← he]
  have hi : IntervalIntegrable (δ h) volume 0 u :=
    (p.integrable h hh).mono_set (by
      rw [uIcc_of_le hu.1,uIcc_of_le hh.1]
      exact Icc_subset_Icc_right hu.2)
  exact intervalIntegral.integral_mono_on hu.1 hi
    ((continuous_const.mul continuous_id').intervalIntegrable _ _)
    (fun z hz => (p.upper h hh z ⟨hz.1,hz.2.trans hu.2⟩).2)

theorem Excess.proposal (p : Excess K δ σ T) (hs : 0 ≤ σ)
    {h : ℝ} (hh : h ∈ Icc 0 T) :
    (K h).real (Ioo 0 h) ≤ 1 - exp (-(σ*T^2/2)) := by
  have := p.prob h hh
  have he := p.floor hh (show h ∈ Icc 0 h from ⟨hh.1,le_rfl⟩)
  have hl : exp (-(σ*T^2/2)) ≤ exp (-(σ*h^2/2)) :=
    exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1 hh.2 2) hs])
  have hd : Ioo 0 h ⊆ (Ioi h)ᶜ := fun _ hu => not_lt_of_ge hu.2.le
  refine (measureReal_mono hd).trans ?_
  rw [probReal_compl_eq_one_sub measurableSet_Ioi]
  linarith

theorem Excess.finish_bounds (p : Excess K δ σ T) (hs : 0 ≤ σ) (n : ℕ)
    {h : ℝ} (hh : h ∈ Icc 0 T) :
    ENNReal.ofReal (1 - (1 - exp (-(σ*T^2/2)))^n) ≤ finish K n h ∧
    finish K n h ≤ 1 := by
  let r := 1 - exp (-(σ*T^2/2))
  have hr : 0 ≤ r := sub_nonneg.mpr (exp_le_one_iff.mpr (by
    linarith only [mul_nonneg hs (sq_nonneg T)]))
  have hr' : r < 1 := sub_lt_self _ (exp_pos _)
  induction n generalizing h with
  | zero => simp [finish]
  | succ n ih =>
    have := p.prob h hh
    let S := Ioo 0 h
    have hS : MeasurableSet S := measurableSet_Ioo
    have hw (z) (hz : z ∈ S) : h-z ∈ Icc 0 T :=
      ⟨sub_nonneg.mpr hz.2.le,(sub_le_self h hz.1.le).trans hh.2⟩
    rw [finish]
    constructor
    · have hl : (∫⁻ _z in S, ENNReal.ofReal (1-r^n) ∂K h) ≤
          ∫⁻ z in S, finish K n (h-z) ∂K h := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with z hz
        exact (ih (hw z hz)).1
      refine le_trans ?_ (add_le_add_right hl _)
      rw [setLIntegral_const,← ofReal_measureReal (μ := K h) (s := S) (measure_ne_top _ _),
        ← ofReal_measureReal (μ := K h) (s := Sᶜ) (measure_ne_top _ _)]
      have hn := sub_nonneg.mpr (pow_le_one₀ hr hr'.le (n := n))
      rw [← ENNReal.ofReal_mul hn,← ENNReal.ofReal_add measureReal_nonneg
        (mul_nonneg hn measureReal_nonneg),probReal_compl_eq_one_sub hS]
      apply ENNReal.ofReal_le_ofReal
      change 1-r^(n+1) ≤ _
      rw [pow_succ]
      have hp : (K h).real S ≤ r := p.proposal hs hh
      linarith only [mul_le_mul_of_nonneg_left hp (pow_nonneg hr n)]
    · have hu : (∫⁻ z in S, finish K n (h-z) ∂K h) ≤ ∫⁻ _z in S, 1 ∂K h := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with z hz
        exact (ih (hw z hz)).2
      refine (add_le_add_right hu _).trans ?_
      rw [setLIntegral_const,one_mul,add_comm,measure_add_measure_compl hS,measure_univ]

/-- In particular there is no infinite run of rejections on this flight.
The bound is uniform over the anchor and includes a zero excess rate. -/
theorem Excess.finish_one (p : Excess K δ σ T) (hs : 0 ≤ σ)
    {h : ℝ} (hh : h ∈ Icc 0 T) : (⨆ n, finish K n h) = 1 := by
  apply le_antisymm (iSup_le fun n => (p.finish_bounds hs n hh).2)
  have hr : 0 ≤ 1 - exp (-(σ*T^2/2)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by
    linarith only [mul_nonneg hs (sq_nonneg T)]))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr (sub_lt_self _ (exp_pos _))
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x := (1:ℝ))).sub ht)
  rw [sub_zero,ENNReal.ofReal_one] at he
  exact le_of_tendsto he (Eventually.of_forall fun n =>
    (p.finish_bounds hs n hh).1.trans (le_iSup (finish K · h) n))

/-- The race with genuine rate a and excess δ has the same survival and
marked branch densities as thinning their sum. This identity also covers
vanishing rates, since it never divides by an intensity. -/
theorem race_split {a δ : ℝ → ℝ} {u : ℝ} (ha : IntervalIntegrable a volume 0 u)
    (hd : IntervalIntegrable δ volume 0 u) (ha₀ : 0 ≤ a u) (hd₀ : 0 ≤ δ u)
    (y z : ℝ≥0∞) :
    ENNReal.ofReal (exp (-(∫ t in (0:ℝ)..u, a t + δ t))) *
      (ENNReal.ofReal (a u + δ u) *
        ∫⁻ w, if w * (a u + δ u) < a u then y else z ∂Stream.uniform) =
    ENNReal.ofReal (exp (-(∫ t in (0:ℝ)..u, a t))) *
      ENNReal.ofReal (exp (-(∫ t in (0:ℝ)..u, δ t))) *
        (ENNReal.ofReal (a u)*y + ENNReal.ofReal (δ u)*z) := by
  rw [Race.coin ha₀ (le_add_of_nonneg_right hd₀),add_sub_cancel_left,
    intervalIntegral.integral_add ha hd,neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

/-- Erasing the independently inserted finite null histories preserves
the law of any finite genuine skeleton, including its last censored leg.
A leg can have its own excess clock and its own speed. -/
theorem erase {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (legs : Ω → List J) (K : J → ℝ → Measure ℝ) (δ : J → ℝ → ℝ → ℝ)
    (σ T : J → ℝ) (hp : ∀ j, Excess (K j) (δ j) (σ j) (T j))
    (hs : ∀ j, 0 ≤ σ j) (ht : ∀ j, 0 ≤ T j) :
    μ.withDensity (fun ω => ((legs ω).map
      (fun j => ⨆ n, finish (K j) n (T j))).prod) = μ := by
  have ho (j) := (hp j).finish_one (hs j) (show T j ∈ Icc 0 (T j) from ⟨ht j,le_rfl⟩)
  have h (l : List J) : (l.map (fun j => ⨆ n, finish (K j) n (T j))).prod = 1 := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,List.prod_cons,ho,ih,one_mul]
  simp_rw [h]
  simp

end BPS.GeneralRate
