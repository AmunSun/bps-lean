module

public import BPS.Flight
public import BPS.Warm
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Endpoint moments via exponential tilting. The second moment of the density
is used under a logarithm; no bounded warm-start constant is required. -/

public section

open MeasureTheory Real Set
open BPS.Parity
namespace BPS.Moments

variable {E : Type*} [MeasurableSpace E] {μ ρ : Measure E}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

/-- A direct proof of the log-moment estimate used for the two endpoints.
The input ∫ (dρ/dμ) dρ is the second moment under μ. -/
theorem energy {d M : ℝ} (hm : 0 ≤ M)
    (h : ρ ≪ μ) (hi : Integrable (fun x => (ρ.rnDeriv μ x).toReal) ρ)
    (h2 : (∫ x, (ρ.rnDeriv μ x).toReal ∂ρ) ≤ cap*(1+M))
    {V : E → ℝ} (hv : Integrable V ρ)
    (hg : Integrable (fun x => exp (V x / 2)) μ)
    (hexp : (∫ x, exp (V x / 2) ∂μ) ≤ exp (d*log 2)) :
    (∫ x, V x ∂ρ) ≤ 2*Flight.moment d M := by
  let r := fun x => (ρ.rnDeriv μ x).toReal
  let a := log (cap*(1+M))
  let b := d*log 2
  let w := fun x => 1 + (V x - 2*(a+b))/4
  have hw : Integrable w ρ :=
    (integrable_const (1:ℝ)).add ((hv.sub (integrable_const _)).div_const _)
  have hri := (integrable_toReal_rnDeriv_mul_iff h).mpr hi
  have hwi := (integrable_toReal_rnDeriv_mul_iff h).mpr hw
  have hu : (∫ x, 2*(r x * w x) ∂μ) ≤
      ∫ x, exp (-a)*(r x * r x) + exp (-b)*exp (V x / 2) ∂μ := by
    refine integral_mono (hwi.const_mul _) ((hri.const_mul _).add (hg.const_mul _)) ?_
    intro x
    change 2*(r x*w x) ≤ exp (-a)*(r x*r x) + exp (-b)*exp (V x / 2)
    have h1 : w x ≤ exp ((V x - 2*(a+b))/4) := by
      unfold w
      rw [add_comm]
      exact add_one_le_exp _
    have hs := sq_nonneg (r x * exp (-a/2) - exp (V x/4-b/2))
    rw [sub_sq, mul_pow, sq (exp _), sq (exp _), ← exp_add, ← exp_add,
      show -a/2 + -a/2 = -a by ring, show V x/4-b/2+(V x/4-b/2) = -b+V x/2 by ring,
      exp_add (-b), show 2 * (r x * exp (-a/2)) * exp (V x/4-b/2) =
        2*r x * exp ((V x - 2*(a+b))/4) by
          rw [mul_assoc, mul_assoc, ← exp_add]
          ring_nf] at hs
    linarith only [hs, mul_le_mul_of_nonneg_left h1 (show 0 ≤ r x from ENNReal.toReal_nonneg)]
  have hcap : 0 < cap := by linarith [cap_bounds.1]
  have ha : exp a = cap*(1+M) := exp_log (by positivity)
  have hA : exp (-a)*(∫ x, r x ∂ρ) ≤ 1 := by
    rw [exp_neg, ha, inv_mul_le_iff₀ (by positivity), mul_one]
    exact h2
  have hB : exp (-b)*(∫ x, exp (V x / 2) ∂μ) ≤ 1 := by
    rw [exp_neg, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hexp
  rw [integral_const_mul, integral_add (hri.const_mul _) (hg.const_mul _),
    integral_const_mul, integral_const_mul] at hu
  unfold r at hu
  rw [integral_toReal_rnDeriv_mul h, integral_toReal_rnDeriv_mul h] at hu
  have h3 : (∫ x, w x ∂ρ) ≤ 1 := by unfold r at hA; linarith only [hA,hB,hu]
  unfold w at h3
  erw [integral_add (integrable_const (1:ℝ)) ((hv.sub (integrable_const (2*(a+b)))).div_const 4),
    integral_div, integral_sub hv (integrable_const _)] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  change (∫ x, V x ∂ρ) ≤ 2*(a+b)
  linarith

/-- Convexity about a minimizer gives the partition bound by the
change of variables x ↦ (x+x⋆)/2. The ambient measure need not be normalized. -/
theorem partition [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] (m : Measure E) [Measure.IsAddHaarMeasure m]
    {U V : E → ℝ} (hu : Measurable U) (hv : Measurable V)
    (hz : 0 < ∫ x, U x ∂m) (hc : ConvexOn ℝ univ V)
    {x₀ : E} (h0 : V x₀ = 0) {c : ℝ} (hp : 0 < c) (huv : ∀ x, U x = c * exp (-V x)) :
    Integrable (fun x => exp (V x / 2)) (Weighted.law m U) ∧
    (∫ x, exp (V x / 2) ∂Weighted.law m U) ≤ exp ((Module.finrank ℝ E : ℝ)*log 2) := by
  let F := fun x => U ((2:ℝ)⁻¹ • (x + x₀))
  have hF : (∫ x, F x ∂m) = 2^Module.finrank ℝ E * ∫ x, U x ∂m := by
    have ht := integral_add_right_eq_self (μ := m) (fun x => U ((2:ℝ)⁻¹ • x)) x₀
    rw [Measure.integral_comp_inv_smul_of_nonneg m U (by norm_num : (0:ℝ) ≤ 2), smul_eq_mul] at ht
    exact ht
  have hfi : Integrable F m := Integrable.of_integral_ne_zero (by rw [hF]; positivity)
  have hge (x) : 0 ≤ U x := by rw [huv]; positivity
  have hb (x) : U x * exp (V x/2) ≤ F x := by
    have hh := hc.2 (mem_univ x) (mem_univ x₀)
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
    rw [h0, smul_eq_mul, smul_eq_mul, ← smul_add] at hh
    unfold F
    rw [huv, huv, mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hp.le
  have hi : Integrable (fun x => U x * exp (V x / 2)) m := by
    apply hfi.mono' (hu.mul (hv.div_const _).exp).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hge x) (exp_pos _).le)]
      exact hb x
  constructor
  · unfold Weighted.law
    rw [integrable_withDensity_iff_integrable_smul' (hu.div_const _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (div_nonneg (hge _) hz.le), smul_eq_mul,
      div_mul_eq_mul_div] using hi.div_const (∫ x, U x ∂m)
  · have h := Weighted.weighted_event hu hge hz MeasurableSet.univ (fun x => exp (V x / 2))
    rw [setIntegral_univ, setIntegral_univ] at h
    rw [h, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2), div_le_iff₀ hz, ← hF]
    exact integral_mono hi hfi hb

/-- Signed endpoint estimate using the actual velocity second moment.
Only the pointwise gradient bound and the position energy are needed; position
and velocity need not be independent. -/
theorem slope {d β M : ℝ} {σ : Measure (E × E)} {V : E → ℝ}
    {S speed : E × E → ℝ}
    (hb : 0 ≤ β) (hV : Integrable (fun z => V z.1) σ)
    (hM : (∫ z, V z.1 ∂σ) ≤ 2*M)
    (hs : Integrable S σ) (hi : Integrable (fun z => speed z ^ 2) σ)
    (hd : (∫ z, speed z ^ 2 ∂σ) = d)
    (hpoint : ∀ z, 0 ≤ V z.1 ∧ S z ^ 2 ≤ speed z ^ 2 * (2*β*V z.1)) :
    |∫ z, S z ∂σ| ≤ 2*√(β*d*M) := by
  have hdp : 0 ≤ d := hd ▸ integral_nonneg (μ := σ) fun z => sq_nonneg (speed z)
  have hmp : 0 ≤ M := by
    have hv : 0 ≤ ∫ z, V z.1 ∂σ := integral_nonneg (fun z => (hpoint z).1)
    linarith
  have h : discrim d (-2*(∫ z, S z ∂σ)) (4*β*M) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have hu : 0 ≤ ∫ z, t^2*speed z^2 + (-2*t)*S z + (2*β)*V z.1 ∂σ := by
      apply integral_nonneg
      intro z
      change 0 ≤ t^2*speed z^2 + (-2*t)*S z + (2*β)*V z.1
      have hp := (hpoint z).1
      have hj : 2*t*S z ≤ t^2*speed z^2 + (2*β)*V z.1 := by
        apply le_of_sq_le_sq _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_left (hpoint z).2 (sq_nonneg t),
          sq_nonneg (t^2*speed z^2 - (2*β)*V z.1)]
      linarith only [hj]
    erw [integral_add ((hi.const_mul (t^2)).add (hs.const_mul (-2*t))) (hV.const_mul (2*β)),
      integral_add (hi.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, hd] at hu
    linarith only [hu, mul_le_mul_of_nonneg_left hM hb]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, sq_sqrt (by positivity)]
  unfold discrim at h
  linarith only [h]

/-- Data processing for the time-T₀ transition. K is a stationary two-time
law, with both marginals μ. Weighting the initial position by dρ/dμ gives τ
as the final marginal. This proof also applies to nonreversible transitions. -/
theorem contraction {K : Measure (E × E)} {τ : Measure E} [IsProbabilityMeasure τ]
    (hfst : K.map Prod.fst = μ) (hsnd : K.map Prod.snd = μ)
    (ha : ρ ≪ μ) (ha' : τ ≪ μ)
    (hi : Integrable (fun x => (ρ.rnDeriv μ x).toReal) ρ)
    (hi' : Integrable (fun x => (τ.rnDeriv μ x).toReal) τ)
    (he : ∀ f : E → ℝ, Measurable f → Integrable f τ →
      (∫ z, (ρ.rnDeriv μ z.1).toReal * f z.2 ∂K) = ∫ x, f x ∂τ) :
    (∫ x, (τ.rnDeriv μ x).toReal ∂τ) ≤ ∫ x, (ρ.rnDeriv μ x).toReal ∂ρ := by
  let r := fun x => (ρ.rnDeriv μ x).toReal
  let w := fun x => (τ.rnDeriv μ x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hw : Measurable w := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hri : Integrable (fun z => r z.1*r z.1) K := by
    apply (integrable_map_measure (hr.mul hr).aestronglyMeasurable measurable_fst.aemeasurable).mp
    rw [hfst]
    exact (integrable_toReal_rnDeriv_mul_iff ha).mpr hi
  have hwi : Integrable (fun z => w z.2*w z.2) K := by
    apply (integrable_map_measure (hw.mul hw).aestronglyMeasurable measurable_snd.aemeasurable).mp
    rw [hsnd]
    exact (integrable_toReal_rnDeriv_mul_iff ha').mpr hi'
  have hh : (∫ z, r z.1*w z.2 ∂K) ≤
      ∫ z, (r z.1*r z.1 + w z.2*w z.2)/2 ∂K := by
    have h : Integrable (fun z => r z.1*w z.2) K := by
      apply ((hri.add hwi).div_const 2).mono'
        ((hr.comp measurable_fst).mul (hw.comp measurable_snd)).aestronglyMeasurable
      refine ae_of_all _ fun z => ?_
      change ‖r z.1*w z.2‖ ≤ (r z.1*r z.1+w z.2*w z.2)/2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      linarith only [sq_nonneg (r z.1 - w z.2)]
    apply integral_mono h ((hri.add hwi).div_const _)
    intro z
    change r z.1*w z.2 ≤ (r z.1*r z.1+w z.2*w z.2)/2
    linarith only [sq_nonneg (r z.1 - w z.2)]
  have hf : (∫ z, r z.1*r z.1 ∂K) = ∫ x, r x ∂ρ := by
    have hh := integral_map (μ := K) measurable_fst.aemeasurable (hr.mul hr).aestronglyMeasurable
    rw [hfst] at hh
    exact hh.symm.trans (integral_toReal_rnDeriv_mul ha)
  have hs : (∫ z, w z.2*w z.2 ∂K) = ∫ x, w x ∂τ := by
    have hh := integral_map (μ := K) measurable_snd.aemeasurable (hw.mul hw).aestronglyMeasurable
    rw [hsnd] at hh
    exact hh.symm.trans (integral_toReal_rnDeriv_mul ha')
  rw [integral_div, integral_add hri hwi, hf, hs] at hh
  have he' : (∫ z, r z.1*w z.2 ∂K) = ∫ x, w x ∂τ := he w hw hi'
  change (∫ x, w x ∂τ) ≤ ∫ x, r x ∂ρ
  linarith only [hh,he']

/-- At the end of the covering interval, σ is the joint position/velocity
law. Its position marginal contracts in L² relative to the proposal. -/
structure Cover (m : Measure E) (U V : E → ℝ) (ρ : Measure E)
    (σ : Measure (E × E)) (S speed : E × E → ℝ) (d β initial terminal : ℝ) : Prop where
  initial_eq : initial = ∫ x, V x ∂ρ
  terminal_eq : terminal = ∫ z, S z ∂σ
  first : Integrable V ρ
  last : Integrable V (σ.map Prod.fst)
  ac : σ.map Prod.fst ≪ Weighted.law m U
  finite : Integrable (fun x => ((σ.map Prod.fst).rnDeriv (Weighted.law m U) x).toReal)
    (σ.map Prod.fst)
  stationary : ∃ K : Measure (E × E), K.map Prod.fst = Weighted.law m U ∧
    K.map Prod.snd = Weighted.law m U ∧
    ∀ f : E → ℝ, Measurable f → Integrable f (σ.map Prod.fst) →
      (∫ z, (ρ.rnDeriv (Weighted.law m U) z.1).toReal * f z.2 ∂K) = ∫ x, f x ∂σ.map Prod.fst
  slope : Integrable S σ
  velocity : Integrable (fun z => speed z ^ 2) σ
  speed_sq : (∫ z, speed z ^ 2 ∂σ) = d
  smooth : ∀ z, 0 ≤ V z.1 ∧ S z ^ 2 ≤ speed z ^ 2 * (2*β*V z.1)

theorem bounds [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] {m : Measure E} [Measure.IsAddHaarMeasure m]
    {σ : Measure (E × E)} [IsProbabilityMeasure σ]
    {S speed : E × E → ℝ} {U V : E → ℝ} {d β initial terminal M : ℝ}
    (hd : d = (Module.finrank ℝ E : ℝ)) (hb : 0 ≤ β) (hm : 0 ≤ M)
    (hu : Measurable U) (hv : Measurable V) (hz : 0 < ∫ x, U x ∂m)
    (hc : ConvexOn ℝ univ V) {x₀ : E} (h0 : V x₀ = 0)
    {c : ℝ} (hp : 0 < c) (huv : ∀ x, U x = c * exp (-V x))
    [IsProbabilityMeasure (Weighted.law m U)] (hρ : ρ ≪ Weighted.law m U)
    (hi : Integrable (fun x => (ρ.rnDeriv (Weighted.law m U) x).toReal) ρ)
    (h2 : (∫ x, (ρ.rnDeriv (Weighted.law m U) x).toReal ∂ρ) ≤ cap*(1+M))
    (h : Cover m U V ρ σ S speed d β initial terminal) :
    initial ≤ 2*Flight.moment d M ∧ |terminal| ≤ 2*√(β*d*Flight.moment d M) := by
  obtain ⟨hg,hg'⟩ := partition m hu hv hz hc h0 hp huv
  rw [← hd] at hg'
  have : IsProbabilityMeasure (σ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  rw [h.initial_eq,h.terminal_eq]
  refine ⟨energy hm hρ hi h2 h.first hg hg',?_⟩
  obtain ⟨K,hfst,hsnd,he⟩ := h.stationary
  have hL := contraction hfst hsnd hρ h.ac hi h.finite he
  have ht := energy hm h.ac h.finite (hL.trans h2) h.last hg hg'
  rw [integral_map measurable_fst.aemeasurable hv.aestronglyMeasurable] at ht
  exact slope hb ((integrable_map_measure hv.aestronglyMeasurable
    measurable_fst.aemeasurable).mp h.last) ht h.slope h.velocity h.speed_sq h.smooth

end BPS.Moments
