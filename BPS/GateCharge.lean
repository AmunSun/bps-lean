module

public import BPS.GateCost

/-! The reset correction integrated against the actual first-event survival, not an assumed compensator. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

noncomputable def budget (ρ : ℝ) (z : Phase E) :=
  ENNReal.ofReal (√(2*ρ/π)*‖z.2‖)

omit [BorelSpace E] in
theorem first_reject (hg : 0 ≤ γ) (hr : 0 ≤ ρ) (ht : 0 ≤ T) (z : Phase E) :
    a.rejected γ T z ≤ a.pay γ (budget ρ) T z := by
  let σ := ρ*‖z.2‖^2
  have hs : 0 ≤ σ := mul_nonneg hr (sq_nonneg _)
  let c := √(2*ρ/π)*‖z.2‖
  let A := fun t => a.liveA γ t z
  let δ := fun t => a.upper t z - b.rate (fly t z)
  let F := fun t => A t * Reset.R σ t
  let f := fun t => A t * δ t
  let g := fun t => A t * c
  let D' := fun t => A t * (deriv (Reset.R σ) t - (γ + a.upper t z) * Reset.R σ t)
  have hA : Continuous A := a.survival γ z
  have hR : Continuous (Reset.R σ) :=
    continuous_iff_continuousAt.mpr fun t => (Reset.ode hs t).continuousAt
  have h₁ := a.along z 0 T
  have h₂ : Continuous (fun t => b.rate (fly t z)) :=
    b.rate_cont.comp (show Continuous (fun t => fly t z) by unfold fly; fun_prop)
  have hf : IntervalIntegrable f volume 0 T :=
    (h₁.sub (h₂.intervalIntegrable _ _)).continuousOn_mul hA.continuousOn
  have hG : Continuous g := hA.mul continuous_const

  have hc : Continuous (deriv (Reset.R σ)) := by
    simp_rw [funext fun t => (Reset.ode hs t).deriv]
    fun_prop
  have hr' (t : ℝ) : HasDerivAt (Reset.R σ) (deriv (Reset.R σ) t) t :=
    (Reset.ode hs t).differentiableAt.hasDerivAt
  obtain ⟨hd,hdF⟩ := survival_test (γ := γ) h₁ hr' hc
  change IntervalIntegrable D' volume 0 T at hd
  change (∫ t in (0:ℝ)..T, D' t) = F T - F 0 at hdF
  have hle : (∫ t in (0:ℝ)..T, f t + D' t) ≤ ∫ t in (0:ℝ)..T, g t := by
    apply intervalIntegral.integral_mono_on ht (hf.add hd)
      (hG.intervalIntegrable _ _)
    intro t h
    have hh := Reset.drift_bound hr (norm_nonneg _) h.1 (a.slack z t h.1)
      (show 0 ≤ b.rate (fly t z) from le_max_right _ _) hg
    unfold Reset.drift at hh
    change f t + D' t ≤ g t
    unfold f D' g δ σ c
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ A t from (exp_pos _).le)]
  rw [intervalIntegral.integral_add hf hd,
    hdF,
    show F 0 = 0 by simp [F,Reset.zero hs],sub_zero,intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht] at hle
  have hfn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (a.dominates z t h.1.le))
  have hgn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] g := ae_of_all _ fun _ =>
    mul_nonneg (exp_pos _).le (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
  have hcost := ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right
    (show 0 ≤ F T from mul_nonneg (exp_pos _).le (Reset.bound hs ht).1)).trans hle)
  rw [ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hf) hfn,
    ofReal_integral_eq_lintegral_ofReal (hG.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hgn,
    Time.restrict] at hcost
  have ha (t : ℝ) : 0 ≤ A t := (exp_pos _).le
  simp only [f,g,ENNReal.ofReal_mul (ha _)] at hcost
  exact hcost

end Gate
end BPS.Blocks
