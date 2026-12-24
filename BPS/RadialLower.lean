module

public import BPS.RadialStart

/-! Lower bounds in F.2 from the comparison and dynamical identities. -/
public section
open Real MeasureTheory Set
namespace BPS.Radial

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem true_bounces {k t a m n : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (ha : 0 < a)
    {R S : Ω → ℝ} (hr : Measurable R) (hs : Measurable S)
    (hm : μ.real {x | R x ≤ m} = 1/2) (hn : ∀ x, 0 ≤ R x)
    (ν : ℝ → Measure Ω) [∀ s, IsProbabilityMeasure (ν s)]
    (hi : Integrable R (start μ R m)) (hj : Integrable R (ν (√a*t)))
    (dom : ∀ s ∈ Icc 0 (√a*t), ∀ A, MeasurableSet A → (ν s).real A ≤ 2*μ.real A)
    (ball : ∀ u : ℝ, 0 ≤ u → μ.real {x | |S x| ≤ u} ≤ 2*k*u)
    (hv : ∀ s ∈ Icc 0 (√a*t), Integrable S (ν s))
    (hint : IntegrableOn (fun s => ∫ x, |S x| ∂ν s) (Ioc 0 (√a*t)))
    (comp : 2*n = (∫ s in Ioc 0 (√a*t), ∫ x, |S x| ∂ν s) +
      ((∫ x, R x ∂ν (√a*t)) - ∫ x, R x ∂start μ R m)/2) :
    √a*t/(16*k) ≤ n := by
  have hT : 0 ≤ √a*t := by positivity
  have hR := radius_increases hr hm hn hi hj (dom _ ⟨hT,le_rfl⟩)
  refine bounce_count _ _ _ _ _ hk comp (by linarith) ?_
  have hu (s) (hs' : s ∈ Icc 0 (√a*t)) : 1/(8*k) ≤ ∫ x, |S x| ∂ν s := by
    apply abs_moment hk hs (hv s hs')
    intro u hu
    refine (dom s hs' _ (measurableSet_le
      (show Measurable (fun x => |S x|) by fun_prop) measurable_const)).trans ?_
    linarith [ball u hu]
  have he := integral_mono_ae
    (integrableOn_const (μ := volume) (s := Ioc 0 (√a*t)) (C := 1/(8*k)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    hint (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
      exact hu s ⟨h.1.le,h.2⟩)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hT,sub_zero,smul_eq_mul,
    ← mul_div_assoc,mul_one] at he
  exact he

/-- The distribution-function test after changing variable to the
stationary quantile. D is the final CDF in these coordinates. -/
theorem test_lower {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1/2) (D : ℝ → ℝ)
    (htv : ∀ u ∈ Icc (0:ℝ) 1, D u ≤ u+ε)
    (hi : IntegrableOn (fun u => weight ε u * (min (2*u) 1 - D u)) (Ioc 0 1)) :
    (1-2*ε)^3/12 ≤ ∫ u in Ioc (0:ℝ) 1, weight ε u * (min (2*u) 1 - D u) := by
  rw [← weight_mass he he',intervalIntegral.integral_of_le zero_le_one]
  have hc : Continuous (fun u => weight ε u ^ 2) := by unfold weight; fun_prop
  refine integral_mono_ae (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [mul_comm]
  apply layer_test
  linarith [median_contrast u,htv u ⟨hu.1.le,hu.2⟩]


theorem time_lower {ε a A t : ℝ} (he : 0 ≤ ε) (he' : ε < 1/2)
    (ha : 0 < a) (hA : 0 < A) (ht : 0 ≤ t)
    (D : ℝ → ℝ) (htv : ∀ u ∈ Icc (0:ℝ) 1, D u ≤ u+ε)
    (hi : IntegrableOn (fun u => weight ε u * (min (2*u) 1 - D u)) (Ioc 0 1))
    (P : Measure Ω) (F G : Ω → ℝ) (hf : MemLp F 2 P) (hg : MemLp G 2 P)
    (flux : (∫ u in Ioc (0:ℝ) 1, weight ε u * (min (2*u) 1 - D u)) = ∫ x, F x*G x ∂P)
    (dissipation : (∫ x, F x^2 ∂P) ≤ 2)
    (moment : (∫ x, G x^2 ∂P) ≤ √a*t*(√(2/π)*A*((1-2*ε)^3/12))) :
    (1-2*ε)^3/(24*√(2/π)*A*√a) ≤ t := by
  have hJ := test_lower he he' D htv hi
  rw [flux] at hJ
  have hM : 0 < (1-2*ε)^3/12 := by
    have : 0 < 1-2*ε := by linarith
    positivity
  have h₁ := hJ.trans ((square_pair hf hg).trans
    (sqrt_le_sqrt (mul_le_mul dissipation moment (integral_nonneg fun _ => sq_nonneg _) (by norm_num))))
  rw [le_sqrt hM.le (by positivity)] at h₁
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hM
  linarith only [h₁]

end BPS.Radial
