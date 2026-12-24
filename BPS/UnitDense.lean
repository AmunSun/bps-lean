module

public import BPS.UnitCompact

/-! Density of the compact generator range on centered functions, without assuming a gap. -/
@[expose] public section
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

variable [IsProbabilityMeasure (law volume b.U)] {a : ℝ}


theorem flat_limit (ha : b.α = 1) (hz : 0 < ∫ x, b.U x)
    {w : b.PosL} (hw : w ∈ (b.posRange e 0)ᗮ)
    (hk : SecondOrder.Test k) (v : E) : (∫ x, w x * part v k x) = 0 := by
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp
    (show w ∈ closure (b.posRange e 1 : Set b.PosL) from b.resolvent_dense e hz w)
  choose u hu he using (show ∀ n, ∃ f, SecondOrder.Test f ∧
    ⇑(y n) =ᵐ[law volume b.U] fun x => 1*f x + b.positionL e f x from hy)
  let l := fun n => (b.compact_L_mem e (hu n) hz).toLp _
  have hl (n) : ⇑(l n) =ᵐ[law volume b.U] b.positionL e (u n) :=
    (b.compact_L_mem e (hu n) hz).coeFn_toLp
  have hlim : Tendsto l atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => b.resolvent_contraction e hz hw (hu n) (he n) (hl n))
    simpa using (ht.sub_const w).norm
  have ht' : Tendsto (fun n => y n - l n) atTop (𝓝 w) := by simpa using ht.sub hlim

  let D := fun i => (b.pos_test_mem ((hu i).partial v)).toLp _
  have hd : Tendsto D atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun i => b.derivative_le e ha hz (hu i) (hl i) v)
    simpa using hlim.norm.const_mul ‖v‖
  let q := (b.local_test hk).toLp _
  let r := (b.local_test (hk.partial v)).toLp _
  have h₁ := ht'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := r))
  have h₂ := (hd.inner (𝕜 := ℝ) (tendsto_const_nhds (x := q))).neg
  rw [inner_zero_left,neg_zero] at h₂
  have heq : ⟪w,r⟫ = 0 := by
    apply tendsto_nhds_unique h₁
    apply h₂.congr
    intro i
    have h₃ : ⇑(y i - l i) =ᵐ[law volume b.U] u i := by
      filter_upwards [Lp.coeFn_sub (y i) (l i),he i,hl i] with x h₃ h₄ h₅
      simp only [h₃,Pi.sub_apply,h₄,h₅,one_mul,add_sub_cancel_right]
    change -⟪D i,q⟫ = ⟪y i-l i,r⟫
    rw [b.local_pair hz k (b.pos_test_mem ((hu i).partial v)).coeFn_toLp (b.local_test hk).coeFn_toLp,
      b.local_pair hz (part v k) h₃ (b.local_test (hk.partial v)).coeFn_toLp,
      (hu i).ibp hk v,neg_div]
  rw [b.local_pair hz (part v k) (Filter.EventuallyEq.rfl (f := ⇑w))
    (b.local_test (hk.partial v)).coeFn_toLp] at heq
  exact (div_eq_zero_iff.mp heq).resolve_right hz.ne'

theorem flat_constant (ha : b.α = 1) (hz : 0 < ∫ x, b.U x)
    {w : b.PosL} (hw : w ∈ (b.posRange e 0)ᗮ) :
    ∃ c : ℝ, ⇑w =ᵐ[volume] fun _ => c := by
  have hi : LocallyIntegrable (⇑w) volume := by
    have h := (b.raw_integrable hz ((Lp.memLp w).integrable (by norm_num))).locallyIntegrable
    have he : (fun x => b.U x * w x * exp (b.V x)) = ⇑w := by
      funext x
      rw [U,exp_neg]
      field_simp
    rw [← he]
    exact h.mul_continuous (Real.continuous_exp.comp b.potential_c1.continuous)
  have he (g : E → ℝ) (hg : SecondOrder.Test g) (x y : E) :
      smear (⇑w) g x = smear (⇑w) g y := by
    apply is_const_of_fderiv_eq_zero ((smear_smooth hi hg).differentiable (by simp))
    intro t
    ext v
    change part v (smear (⇑w) g) t = 0
    rw [smear_part hi hg,smear,convolution_def]
    have hs := b.flat_limit e ha hz hw (reflected_test hg t) v
    rw [reflected_part hg t v] at hs
    simp only [mul_neg,integral_neg,neg_eq_zero] at hs
    exact hs
  let r := fun n : ℕ => 1 / ((n : ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  let κ : ℕ → ContDiffBump (0 : E) :=
    fun n => ⟨r n / 2,r n,half_pos (hr n),half_lt_self (hr n)⟩
  have ht : Tendsto (fun i => (κ i).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := smear_limit hi ht (fun n => by change r n ≤ 2*(r n/2); linarith)
  obtain ⟨x,hx⟩ := hl.exists
  refine ⟨w x,?_⟩
  filter_upwards [hl] with y hy
  exact tendsto_nhds_unique hy (hx.congr (fun n =>
    he _ ⟨(κ n).contDiff_normed,(κ n).hasCompactSupport_normed⟩ x y))

theorem centered_dense (ha : b.α = 1) (hz : 0 < ∫ x, b.U x)
    {p : b.PosL} (hp : (∫ x, p x ∂law volume b.U) = 0) :
    p ∈ (b.posRange e 0).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro w hw
  obtain ⟨c,hc⟩ := b.flat_constant e ha hz hw
  have hac : law volume b.U ≪ volume := withDensity_absolutelyContinuous _ _
  rw [b.pos_inner (EventuallyEq.rfl (f := ⇑p)) (hc.filter_mono hac.ae_le), integral_mul_const,hp,zero_mul]

end BPS.Blocks
