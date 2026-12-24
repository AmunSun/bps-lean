module

public import BPS.PrekopaProduct

/-! Removing boundedness and Borel measurability from the integral comparison. -/

public section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace BPS.PL


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem representative (hf : Integrable f μ) :
    ∃ (v : E → ℝ) (S : Set E), Measurable v ∧ MeasurableSet S ∧
      (∀ᵐ x ∂μ, x ∉ S) ∧ ∀ x, x ∉ S → v x = f x := by
  have hm := hf.aemeasurable
  obtain ⟨S,hS,h₁,h₂⟩ := exists_measurable_superset_of_null (ae_iff.mp hm.ae_eq_mk)
  refine ⟨_,S,hm.measurable_mk,h₁,?_,?_⟩
  · simpa only [ae_iff,not_not,ofPred_mem_eq] using h₂
  intro x hx
  exact (not_not.mp (mt (@hS x) hx)).symm

omit [μ.IsAddHaarMeasure] in
theorem truncate (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (n : ℕ) :
    ∃ u v : E → ℝ, Bounded u ∧ Bounded v ∧
      (∀ x, u x ≤ f x ∧ u x ≤ n ∧ (0 < u x → x ∈ Metric.closedBall (0:E) n)) ∧
      (∀ x ∈ Metric.closedBall (0:E) n, min (f x) (n:ℝ) ≤ v x) ∧
      (∀ᵐ x ∂μ, v x ≤ f x ∧ (x ∈ Metric.closedBall (0:E) n → u x = min (f x) (n:ℝ))) := by
  classical
  obtain ⟨w,S,hw,hS,hs,he⟩ := representative hf
  let K := Metric.closedBall (0:E) n
  have hk : IsCompact K := isCompact_closedBall _ _
  let U (a : ℝ) := K.indicator (fun x => if x ∈ S then a else min (w x) (n:ℝ))
  have H (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ n) : Bounded (U a) := by
    refine ⟨(Measurable.ite hS measurable_const (hw.min measurable_const)).indicator hk.measurableSet,
      ?_,⟨n,?_⟩,?_⟩
    · intro x
      unfold U
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        split
        · exact ha
        next h => rw [he x h]; exact le_min (hn x) (by positivity)
      rw [indicator_of_notMem hx]
    · rintro _ ⟨x,rfl⟩
      unfold U
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        split
        · exact hb
        exact min_le_right _ _
      rw [indicator_of_notMem hx]
      positivity
    apply HasCompactSupport.of_support_subset_isCompact hk
    exact fun x hx => by
      by_contra h
      exact hx (indicator_of_notMem h _)
  refine ⟨U 0,U n,H _ le_rfl (Nat.cast_nonneg _),H _ (Nat.cast_nonneg _) le_rfl,?_,?_,?_⟩
  · intro x
    unfold U
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      refine ⟨?_,?_,fun _ => hx⟩
      · split
        · exact hn x
        next h => rw [he x h]; exact min_le_left _ _
      split
      · positivity
      exact min_le_right _ _
    rw [indicator_of_notMem hx]
    exact ⟨hn x,Nat.cast_nonneg _,fun h => False.elim (lt_irrefl _ h)⟩
  · intro x hx
    unfold U
    rw [indicator_of_mem (show x ∈ K from hx)]
    split
    · exact min_le_right _ _
    next h => rw [he x h]
  filter_upwards [hs] with x hx
  by_cases h : x ∈ K
  · simp only [U,indicator_of_mem h,ite_eq_right hx,he x hx]
    exact ⟨min_le_left _ _,fun _ => trivial⟩
  simp only [U,indicator_of_notMem h]
  exact ⟨hn x,fun hx => False.elim (h hx)⟩

omit [μ.IsAddHaarMeasure] in
theorem lower (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    ∃ u : ℕ → E → ℝ, (∀ n, Bounded (u n)) ∧
      (∀ n x, u n x ≤ f x ∧ u n x ≤ n ∧ (0 < u n x → x ∈ Metric.closedBall (0:E) n)) ∧
      Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  choose u v hu hv h₁ h₂ h₃ using truncate hf hn
  refine ⟨u,hu,h₁,tendsto_integral_of_dominated_convergence f
    (fun n => (hu n).meas.aestronglyMeasurable) hf ?_ ?_⟩
  · intro n
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((hu n).nn x)]
      exact (h₁ n x).1
  filter_upwards [ae_all_iff.mpr h₃] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn₁ hn₂
  have hm : x ∈ Metric.closedBall (0:E) n := by simpa [Metric.mem_closedBall] using hn₁
  rw [(hx n).2 hm,min_eq_left hn₂]

theorem integral (f g h : E → ℝ) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a+c = 1)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) (nh : ∀ x, 0 ≤ h x)
    (pf : 0 < ∫ x, f x ∂μ) (pg : 0 < ∫ x, g x ∂μ) (ph : 0 < ∫ x, h x ∂μ)
    (hm : ∀ x y, 0 < f x → 0 < g y →
      exp (a*log (f x) + c*log (g y)) ≤ h (a • x + c • y)) :
    a*log (∫ x, f x ∂μ) + c*log (∫ x, g x ∂μ) ≤ log (∫ x, h x ∂μ) := by
  obtain ⟨u,hu,huf,hU⟩ := lower hf nf
  obtain ⟨v,hv,hvg,hV⟩ := lower hg ng
  rw [le_log_iff_exp_le ph]
  apply le_of_tendsto ((Real.continuous_exp.tendsto _).comp
    (((hU.log pf.ne').const_mul a).add ((hV.log pg.ne').const_mul c)))
  simp only [Function.comp_def]
  filter_upwards [hU.eventually (lt_mem_nhds pf),hV.eventually (lt_mem_nhds pg)] with n hn₁ hn₂
  obtain ⟨_,w,_,hw,_,h₁,h₂⟩ := truncate hh nh n
  refine le_trans (bounded (μ := μ) _ _ _ a c ha hc hac (hu n) (hv n) hw hn₁ hn₂ ?_)
    (integral_mono_ae hw.integrable hh (h₂.mono fun _ hx => hx.1))
  intro x y hx hy
  obtain ⟨hx₁,hx₂,hx₃⟩ := huf n x
  obtain ⟨hy₁,hy₂,hy₃⟩ := hvg n y
  have hk := convex_closedBall (0:E) (n:ℝ) (hx₃ hx) (hy₃ hy) ha hc hac
  refine le_trans (le_min ?_ ?_) (h₁ _ hk)
  · refine le_trans (exp_le_exp.mpr ?_) (hm _ _ (hx.trans_le hx₁) (hy.trans_le hy₁))
    exact add_le_add (mul_le_mul_of_nonneg_left (log_le_log hx hx₁) ha)
      (mul_le_mul_of_nonneg_left (log_le_log hy hy₁) hc)
  rw [← le_log_iff_exp_le (hx.trans_le hx₂)]
  linarith only [mul_le_mul_of_nonneg_left (log_le_log hx hx₂) ha,
    mul_le_mul_of_nonneg_left (log_le_log hy hy₂) hc,congrArg (fun t => t*log n) hac]

end BPS.PL
