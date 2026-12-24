module

public import BPS.Reversal

/-! Nonaccumulation of the exponential refresh clock and of the delayed
proposal clock on each interval without refreshes (§E.2). -/

public section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped RealInnerProductSpace
namespace BPS.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem hit {X : ℕ → Ω → ℝ} (hi : iIndepFun X P)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hl : ∀ i, P.real {ω | X i ω ≤ 1} = p) :
    ∀ᵐ ω ∂P, ∃ i, 1 < X i ω := by
  let B := {ω | ¬ ∃ i, 1 < X i ω}
  have hb : P.real B ≤ 0 := by
    apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hp hp')
    refine Eventually.of_forall fun n => ?_
    let D := fun i => X i ⁻¹' Iic (1:ℝ)
    have hs : B ⊆ ⋂ i ∈ Finset.range n, D i := by
      intro ω h
      exact mem_iInter₂.mpr fun i _ => le_of_not_gt (fun hu => h ⟨i,hu⟩)
    apply (measureReal_mono hs).trans
    have he := hi.measure_inter_preimage_eq_mul (Finset.range n)
      (sets := fun _ => Iic (1:ℝ)) (fun _ _ => measurableSet_Iic)
    have he' (i) : (P (X i ⁻¹' Iic (1:ℝ))).toReal = p := hl i
    unfold D
    rw [measureReal_def,he,ENNReal.toReal_prod]
    simp [he']
  rw [ae_iff]
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hb ENNReal.toReal_nonneg)
    |>.resolve_right (measure_ne_top _ _)

theorem unbounded {X : ℕ → Ω → ℝ} (hi : iIndepFun X P)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hl : ∀ i, P.real {ω | X i ω ≤ 1} = p)
    (hn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, ∃ n, C < ∑ i ∈ Finset.range n, X i ω := by
  have hh (k : ℕ) : ∀ᵐ ω ∂P, ∃ i, 1 < X (k+i) ω :=
    hit (X := fun i => X (k+i)) (hi.precomp (fun _ _ h => Nat.add_left_cancel h))
      hp hp' (fun i => hl (k+i))
  filter_upwards [ae_all_iff.mpr hh,ae_all_iff.mpr hn] with ω hw hω
  intro C
  by_contra! h
  have hs := summable_of_sum_range_le hω h
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨i,hi'⟩ := hw k
  exact hi'.not_ge (hk (k+i) (Nat.le_add_right _ _)).le

theorem exponentials {X : ℕ → Ω → ℝ} (hi : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) {γ : ℝ} (hg : 0 < γ)
    (hl : ∀ i t, 0 ≤ t → P.real {ω | t < X i ω} = exp (-γ*t)) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, ∃ n, C < ∑ i ∈ Finset.range n, X i ω := by
  have hc (i : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      P.real {ω | X i ω ≤ t} = 1-exp (-γ*t) := by
    have he : {ω | X i ω ≤ t} = {ω | t < X i ω}ᶜ := by ext; simp
    rw [he,probReal_compl_eq_one_sub (measurableSet_lt measurable_const (hm i)),hl i t ht]
  apply unbounded hi (p := 1-exp (-γ*1)) _ _ (fun i => hc i 1 zero_le_one)
  · intro i
    have hh : ∀ᵐ ω ∂P, 0 < X i ω := by
      apply (mem_ae_iff_prob_eq_one (μ := P) (show MeasurableSet {ω | 0 < X i ω} from
        measurableSet_lt measurable_const (hm i))).mpr
      have h := hl i 0 le_rfl
      simp only [mul_zero,exp_zero,measureReal_def] at h
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
      simpa using h
    exact hh.mono fun _ h => h.le
  · rw [sub_nonneg,exp_le_one_iff]
    linarith
  · exact sub_lt_self _ (exp_pos _)

end BPS.Clock

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    (b : Blocks E D)

/-- A hypothetical infinite chain of proposals between successive refreshes. -/
structure Chain (r : ℕ → ℝ) where
  X : ℕ → E
  V : ℕ → E
  t : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ t n
  position : ∀ n, X (n+1) = X n + t n • V n
  velocity : ∀ n, V (n+1) = V n ∨ V (n+1) = Geometry.reflect (b.G (X (n+1))) (V n)
  ring : ∀ n, Clock.hazard ⟪V n,b.G (X n)⟫ (b.β*‖V n‖^2) (t n) = r n

variable {b} {r : ℕ → ℝ} (p : b.Chain r)

theorem Chain.speed (n : ℕ) : ‖p.V n‖ = ‖p.V 0‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p.velocity n with h|h
    · rw [h,ih]
    rw [h,Geometry.speed,ih]

theorem Chain.displacement (n : ℕ) :
    ‖p.X n - p.X 0‖ ≤ (∑ i ∈ Finset.range n, p.t i)*‖p.V 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [p.position,add_sub_right_comm,Finset.sum_range_succ,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (p.nonneg n),p.speed]

theorem Chain.escape (hr : ∀ C : ℝ, ∃ n, C < ∑ i ∈ Finset.range n, r i)
    (T : ℝ) : ∃ n, T < ∑ i ∈ Finset.range n, p.t i := by
  by_contra! hT
  have ht : 0 ≤ T := by simpa using hT 0
  let v := ‖p.V 0‖
  let L := v * (‖b.G (p.X 0)‖ + b.β*(T*v)) + b.β*v^2*T
  have hv : 0 ≤ v := norm_nonneg _
  have hb := b.beta_pos
  have hL : 0 ≤ L := by unfold L; positivity
  have step (i : ℕ) : r i ≤ L * p.t i := by
    have hx : ‖p.X i - p.X 0‖ ≤ T*v := (p.displacement i).trans
      (mul_le_mul_of_nonneg_right (hT i) hv)
    have hh : ‖b.G (p.X i)‖ ≤ ‖b.G (p.X 0)‖ + b.β*(T*v) := by
      have hg := b.smooth.2 (p.X i) (p.X 0)
      have hn := norm_le_norm_add_norm_sub (b.G (p.X 0)) (b.G (p.X i))
      rw [norm_sub_rev] at hn
      linarith only [hn,hg,mul_le_mul_of_nonneg_left hx hb.le]
    have hs := real_inner_le_norm (p.V i) (b.G (p.X i))
    rw [p.speed] at hs
    have hi : p.t i ≤ T := by
      have hh' := hT (i+1)
      rw [Finset.sum_range_succ] at hh'
      linarith only [hh',Finset.sum_nonneg (s := Finset.range i) (fun j _ => p.nonneg j)]
    have hc : Continuous (fun u => max (⟪p.V i,b.G (p.X i)⟫ + b.β*‖p.V i‖^2*u) 0) := by
      fun_prop
    rw [← p.ring,Clock.hazard,intervalIntegral.integral_of_le (p.nonneg i)]
    have hi' : IntegrableOn (fun _ : ℝ => L) (Ioc 0 (p.t i)) := integrableOn_const (by simp)
    have hu := setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      hi' measurableSet_Ioc (fun u hu => by
        apply max_le _ hL
        rw [p.speed]
        exact add_le_add (hs.trans (mul_le_mul_of_nonneg_left hh hv))
          (mul_le_mul_of_nonneg_left (hu.2.trans hi) (by positivity)))
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (p.nonneg i),sub_zero,mul_comm (p.t i) L] at hu
    exact hu
  obtain ⟨n,hn⟩ := hr (L*T)
  apply hn.not_ge
  refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => step i)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hT n) hL

/-- Simultaneous almost sure control for all the intervals in an independent
refresh schedule. No independence between different rows is needed here. -/
theorem no_accumulation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (b : Blocks E D) {γ : ℝ} (hg : 0 < γ)
    {R : ℕ → Ω → ℝ} {A : ℕ → ℕ → Ω → ℝ}
    (hr : iIndepFun R P) (mr : ∀ i, Measurable (R i))
    (lr : ∀ i t, 0 ≤ t → P.real {ω | t < R i ω} = exp (-γ*t))
    (ha : ∀ j, iIndepFun (A j) P) (ma : ∀ j i, Measurable (A j i))
    (la : ∀ j i t, 0 ≤ t → P.real {ω | t < A j i ω} = exp (-t)) :
    ∀ᵐ ω ∂P, (∀ T : ℝ, ∃ n, T < ∑ i ∈ Finset.range n, R i ω) ∧
      ∀ j, ∀ path : b.Chain (fun i => A j i ω),
        ∀ T : ℝ, ∃ n, T < ∑ i ∈ Finset.range n, path.t i := by
  have hh (j) := Clock.exponentials (ha j) (ma j) (γ := 1) zero_lt_one
    (fun i t ht => by simpa using la j i t ht)
  filter_upwards [Clock.exponentials hr mr hg lr,ae_all_iff.mpr hh] with ω hω hω'
  exact ⟨hω,fun j path => path.escape (hω' j)⟩

end BPS.Blocks
