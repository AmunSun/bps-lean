module

public import BPS.GateDirect

/-! Zero refresh: finiteness by comparison, sharp counts by conservation of speed. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

variable {ν : Measure E} [IsProbabilityMeasure ν] (c : b.Initial ν 1)

noncomputable def intensity (b : Blocks E D) (ν : Measure E) (γ T : ℝ) :=
  ∫⁻ t in Ioo 0 T, ∫⁻ z, b.kernel γ (genuine b 0) t z ∂ν.prod (stdGaussian E)

theorem stop_add (γ : ℝ) {f g : Phase E → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    a.stop γ (f+g) n = a.stop γ f n + a.stop γ g n := by
  induction n with
  | zero => funext t z; simp [stop]
  | succ n ih =>
    rw [stop,stop,stop,ih,a.jump_add γ (a.stop_meas γ hf n)]
    funext t z
    simp only [Pi.add_apply,atom,mul_add]
    ac_rfl

omit [CompleteSpace D] in
include c in
theorem initial_budget (ρ : ℝ) :
    (∫⁻ z, budget ρ z ∂ν.prod (stdGaussian E)) ≤ ENNReal.ofReal (√(2*ρ/π)*meanV E) := by
  have hm : Integrable (fun v : E => ‖v‖) (stdGaussian E) := by
    have hi₂ : Integrable (fun v : E => ‖v‖^2) (stdGaussian E) :=
      Integrable.of_integral_ne_zero ((gaussian_speed E).trans_ne c.dimension.ne')
    exact ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hi₂).integrable (by norm_num)
  unfold budget meanV
  rw [lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const,measure_univ,mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal (hm.const_mul _)
    (ae_of_all _ fun _ => by positivity),integral_const_mul]

theorem measurable_genuine (b : Blocks E D) (γ : ℝ) : Measurable (genuine b γ) :=
  measurable_const.add b.rate_cont.measurable.ennreal_ofReal

theorem rate_transfer {γ : ℝ} (p : b.Initial ν γ) (ht : 0 ≤ T) :
    (∫⁻ z, b.kernel γ (genuine b 0) T z ∂ν.prod (stdGaussian E)) =
      ENNReal.ofReal (rateAt p T) := by
  have := p.probability
  have hn (z) : 0 ≤ b.rate z := le_max_right _ _
  have hj : (∫⁻ z, genuine b 0 z ∂b.phaseLaw) ≠ ∞ := by
    have hq := (memLp_two_iff_integrable_sq
      b.rate_cont.measurable.aestronglyMeasurable).mpr (square p)
    simp only [genuine,ENNReal.ofReal_zero,zero_add]
    rw [← ofReal_integral_eq_lintegral_ofReal (hq.integrable (by norm_num)) (ae_of_all _ hn)]
    exact ENNReal.ofReal_ne_top
  rw [transfer p ht (measurable_genuine b 0) hj]
  simp only [genuine,ENNReal.ofReal_zero,zero_add]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_rate p T)
    (ae_of_all _ fun _ => hn _)).symm

include c in
theorem finite_zero (T : ℝ) : intensity b ν 0 T ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (show ENNReal.ofReal (exp T) ≠ ∞ from ENNReal.ofReal_ne_top) (finite_rate c T))
  unfold intensity trueMean
  rw [Time.restrict,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro u hu
  rw [← rate_transfer c hu.1.le,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  exact iSup_le fun n => (unrefreshed b _ n u z).trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hu.2.le))
    (le_iSup (fun k => b.series 1 (genuine b 0) k u z) n))

include c in
theorem zero_rejected (hr : 0 ≤ ρ) (ht : 0 ≤ T) :
    a.nullMean (ν.prod (stdGaussian E)) 0 T ≤ allowance ρ T E := by
  have hf : Measurable (budget ρ : Phase E → ℝ≥0∞) := by unfold budget; fun_prop
  apply iSup_le
  intro n
  refine (lintegral_mono (a.reward_bound 0 hf
    (fun _ h x => a.first_reject le_rfl hr h x) n ht)).trans ?_
  rw [time_average _ 0 T hf]
  refine (setLIntegral_mono' measurableSet_Ioo (fun t ht =>
    (lintegral_mono (fun z => iSup_le fun n => speed_budget b ρ n ht.1.le z)).trans
      (initial_budget c ρ))).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Ioo,sub_zero,mul_comm]
  rfl

theorem split_zero (b : Blocks E D) (ρ : ℝ) (ht : 0 ≤ T) (z : Phase E) :
    b.kernel 0 (bill b ρ 0) T z ≤ b.kernel 0 (genuine b 0) T z + budget ρ z := by
  refine iSup_le fun n => ?_
  change b.series 0 (genuine b 0 + budget ρ) n T z ≤ _
  rw [← direct_stop,stop_add _ _ (measurable_genuine b 0),direct_stop,direct_stop,
    Pi.add_apply,Pi.add_apply]
  exact add_le_add (le_iSup (fun k => b.series 0 (genuine b 0) k T z) n)
    (speed_budget b ρ n ht z)

include c in
theorem zero_events (hr : 0 ≤ ρ) (ht : 0 ≤ T) :
    (∑' n, a.pending (ν.prod (stdGaussian E)) 0 T (n+1)) ≤
      intensity b ν 0 T + allowance ρ T E := by
  have hf : Measurable (budget ρ : Phase E → ℝ≥0∞) := by unfold budget; fun_prop
  refine (a.gradient_budget _ le_rfl ht hr).trans ?_
  have hm : Measurable (bill b ρ 0) := (measurable_genuine b 0).add hf
  rw [time_average _ 0 T hm]
  have hC : allowance ρ T E = ∫⁻ _t in Ioo 0 T, ENNReal.ofReal (√(2*ρ/π)*meanV E) := by
    rw [setLIntegral_const,Real.volume_Ioo,sub_zero,mul_comm]; rfl
  rw [intensity,hC,← lintegral_add_right _ measurable_const]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  refine (lintegral_mono (split_zero b ρ ht.1.le)).trans ?_
  rw [lintegral_add_right _ hf]
  exact add_le_add le_rfl (initial_budget c ρ)

end Gate
end BPS.Blocks
