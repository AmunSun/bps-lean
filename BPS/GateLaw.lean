module

public import BPS.GateOccupation

/-! The joint law of the returned phase and number of events. A term of index n integrates exactly n jumps and one censored flight. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

noncomputable def exactly (γ : ℝ) (f : Phase E → ℝ≥0∞) : ℕ → Reward E
  | 0 => a.atom γ f
  | n+1 => a.jump γ (exactly γ f n)

theorem exact_meas (γ : ℝ) {f : Phase E → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (Function.uncurry (a.exactly γ f n)) := by
  induction n with
  | zero => exact a.atom_meas γ hf
  | succ n ih => exact a.jump_meas γ ih

theorem stop_exact (γ : ℝ) {f : Phase E → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    a.stop γ f n = ∑ i ∈ Finset.range n, a.exactly γ f i := by
  induction n with
  | zero => simp [stop]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    clear ih
    induction n with
    | zero => funext t z; simp [stop,exactly,jump,renew,atom]
    | succ n ih =>
      rw [stop]
      conv => lhs; rw [ih]
      rw [a.jump_add γ (a.stop_meas γ hf n),← add_assoc]
      rfl

theorem jump_sum (γ : ℝ) {W : ℕ → Reward E}
    (hw : ∀ n, Measurable (Function.uncurry (W n))) (t : ℝ) (z : Phase E) :
    a.jump γ (fun s x => ∑' n, W n s x) t z =
    ∑' n, a.jump γ (W n) t z := by
  let r := fun n u => a.waitW γ u z * b.renew γ (W n) (t-u) (fly u z) +
    a.miss γ u z * W n (t-u) (fly u z)
  have hr (n) : Measurable (r n) := by
    have hu : Measurable (fun u => (t-u,fly u z)) := by unfold fly; fun_prop
    exact ((a.wait_meas γ z).mul ((b.renew_meas γ (hw n)).comp hu)).add
      ((a.miss_meas γ z).mul ((hw n).comp hu))
  refine Eq.trans ?_ (lintegral_tsum (μ := volume.restrict (Ioo 0 t))
    (f := r) (fun i => (hr i).aemeasurable))
  apply lintegral_congr
  intro u
  have hx (i) : Measurable (fun w => W i (t-u) ((fly u z).1,w)) :=
    (hw i).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  simp only [r,renew,lintegral_tsum (fun i => (hx i).aemeasurable),
    ← ENNReal.tsum_mul_left,← tsum_add]

theorem exact_sum (γ : ℝ) {f : ℕ → Phase E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (n : ℕ)
    (t : ℝ) (z : Phase E) :
    a.exactly γ (fun x => ∑' i, f i x) n t z = ∑' i, a.exactly γ (f i) n t z := by
  induction n generalizing t z with
  | zero => simp only [exactly,atom,ENNReal.tsum_mul_left]
  | succ n ih =>
    have he := funext fun s => funext (ih s)
    simp only [exactly,he]
    exact a.jump_sum γ (fun i => a.exact_meas γ (hf i) n) t z

omit [BorelSpace E] in
theorem exact_zero (γ : ℝ) (n : ℕ) : a.exactly γ 0 n = 0 := by
  induction n with
  | zero => funext t z; simp [exactly,atom]
  | succ n ih => funext t z; simp [exactly,ih,jump,renew]

variable (μ : Measure (Phase E))

/-- Unnormalised phase law with exactly n jumps. -/
noncomputable def slice (γ T : ℝ) (n : ℕ) : Measure (Phase E) :=
  Measure.ofMeasurable
    (fun A _ => ∫⁻ z, a.exactly γ (A.indicator 1) n T z ∂μ)
    (by rw [Set.indicator_empty]
        change (∫⁻ z, a.exactly γ 0 n T z ∂μ) = 0
        rw [a.exact_zero]
        simp) (by
      intro f hf hd
      have hi : (⋃ i, f i).indicator (1 : Phase E → ℝ≥0∞) =
          fun x => ∑' i, (f i).indicator 1 x := by
        funext x
        by_cases hx : x ∈ ⋃ i, f i
        · rw [indicator_of_mem hx]
          obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          rw [tsum_eq_single i,indicator_of_mem hi]
          intro j hj
          exact indicator_of_notMem (fun h => disjoint_left.mp (hd hj) h hi) _
        rw [indicator_of_notMem hx]
        symm
        refine (tsum_congr (g := fun _ : ℕ => (0:ℝ≥0∞)) ?_).trans (by simp)
        exact fun i =>
          indicator_of_notMem (fun h => hx (mem_iUnion.mpr ⟨i,h⟩)) _
      have hm (i) : Measurable ((f i).indicator (1 : Phase E → ℝ≥0∞)) :=
        measurable_one.indicator (hf i)
      rw [hi]
      simp_rw [a.exact_sum γ hm]
      exact lintegral_tsum fun i => ((a.exact_meas γ (hm i) n).comp
        (measurable_const.prodMk measurable_id)).aemeasurable)

noncomputable def trial (γ T : ℝ) : Measure (Phase E × ℕ) :=
  Measure.sum fun n => (a.slice μ γ T n).map (fun z => (z,n))

theorem returned (γ T : ℝ) {A : Set (Phase E)} (hA : MeasurableSet A) (n : ℕ) :
    (∑ i ∈ Finset.range n, a.slice μ γ T i A) =
    ∫⁻ z, a.stop γ (A.indicator 1) n T z ∂μ := by
  have hf : Measurable (A.indicator (1 : Phase E → ℝ≥0∞)) := measurable_one.indicator hA
  rw [a.stop_exact γ hf n]
  simp only [Finset.sum_apply,slice,Measure.ofMeasurable_apply A hA]
  symm
  apply lintegral_finsetSum
  intro i _
  exact (a.exact_meas γ hf i).comp (measurable_const.prodMk measurable_id)

end Gate
end BPS.Blocks
