module

public import BPS.Cut

/-! Condition on the initial phase before averaging over the independent marks. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}


open Filter Weighted
abbrev Coins (E : Type*) := ℕ → Draw E

theorem conditional_fresh (hg : 0 < γ) (T : ℝ) (z : Phase E) (i : ℕ) :
    IndepFun (fun m => b.atStep T i (z,m)) (fun m => m i) (marks (stdGaussian E) hg) := by
  let R := Finset.range i
  let U : Finset ℕ := {i}
  have hi := (tape_indep (stdGaussian E) hg).indepFun_finset R U (by simp [R,U])
    (fun j => measurable_pi_apply j)
  let fill : (R → Draw E) → Coins E := fun x j => if h : j ∈ R then x ⟨j,h⟩ else 0
  have hm : Measurable fill := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ R
    · simpa only [fill,hj,↓reduceDIte] using
        (measurable_pi_apply (X := fun _ : R => Draw E) (⟨j,hj⟩ : R))
    simp only [fill,hj,↓reduceDIte]
    exact measurable_const
  let H := fun p : R → Draw E => b.atStep T i (z,fill p)
  have he : H ∘ (fun m : Coins E => fun j : R => m j) = fun m => b.atStep T i (z,m) := by
    funext m
    refine b.depends_on T i (z,fill (fun j : R => m j)) (z,m) rfl ?_
    intro j hj
    have h : j ∈ R := Finset.mem_range.mpr hj
    simp [fill,h]
  rw [← he]
  exact hi.comp ((b.measurable_atStep T i).comp (measurable_const.prodMk hm))
    (measurable_pi_apply (⟨i,by simp [U]⟩ : U))

variable {f : Phase E → ℝ≥0∞}

theorem conditional_bound (hg : 0 < γ) (ht : 0 ≤ T) (hf : Measurable f)
    (z : Phase E) (i n : ℕ) :
    (∫⁻ m, valueAt (b.series γ f n) (b.atStep T i (z,m))
      ∂marks (stdGaussian E) hg) ≤ b.kernel γ f T z := by
  induction i generalizing n with
  | zero =>
    change (∫⁻ _ : Coins E, b.series γ f n T z ∂marks (stdGaussian E) hg) ≤ _
    rw [lintegral_const,measure_univ,mul_one]
    exact le_iSup (fun k => b.series γ f k T z) n
  | succ i ih =>
    refine le_trans ?_ (ih (n+1))
    have hy := measurable_pi_apply (X := fun _ : ℕ => Draw E) i
    have hm : Measurable (fun m => b.atStep T i (z,m)) :=
      (b.measurable_atStep T i).comp (measurable_const.prodMk measurable_id)
    have hi := (b.conditional_fresh hg T z i).map_prod_eq_prod_map_map hm.aemeasurable hy.aemeasurable
    rw [tape_law] at hi
    let U := fun r : Record E × Draw E => valueAt (b.series γ f n) (b.stepState r.1 r.2)
    have hu : Measurable U := (b.series_meas γ hf n).comp
      (b.meas_stepState.snd.fst.prodMk b.meas_stepState.fst)
    have := draws_prob (stdGaussian E) hg
    change (∫⁻ m, U (b.atStep T i (z,m),m i) ∂marks (stdGaussian E) hg) ≤ _
    rw [← lintegral_map hu (hm.prodMk hy),hi,lintegral_prod _ hu.aemeasurable,
      lintegral_map hu.lintegral_prod_right' hm]
    apply lintegral_mono
    intro m
    exact b.packet_bound hg hf n _ (by cases i with
      | zero => exact ht
      | succ i => exact (b.advance _ _).1)

variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] (c : b.Initial ρ γ)

@[expose] noncomputable def Initial.expect (c : b.Initial ρ γ)
    (t : ℝ) (f : Phase E → ℝ≥0∞) (z : Phase E) :=
  ∫⁻ m, f (c.read t (z,m)) ∂marks (stdGaussian E) c.positive

theorem series_value_meas (b : Blocks E D) (γ : ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (valueAt (b.series γ f n)) :=
  (b.series_meas γ hf n).comp (measurable_snd.fst.prodMk measurable_fst)

theorem conditional_fatou (b : Blocks E D) (hg : 0 < γ) {t : ℝ} (hu : 0 ≤ t)
    (hf : Measurable f) (z : Phase E) (Y : Coins E → Phase E) (N : Coins E → ℕ)
    (hz : ∀ᵐ m ∂marks (stdGaussian E) hg, ∀ᶠ i in atTop,
      b.atStep t i (z,m) = (Y m,0,N m)) :
    (∫⁻ m, f (Y m) ∂marks (stdGaussian E) hg) ≤ b.kernel γ f t z := by
  let L := fun i (m : Coins E) => valueAt (b.series γ f 1) (b.atStep t i (z,m))
  have hm (i) : Measurable (L i) := by
    have h : Measurable (fun m => b.atStep t i (z,m)) :=
      (b.measurable_atStep t i).comp (measurable_const.prodMk measurable_id)
    exact (b.series_value_meas γ hf 1).comp h

  refine le_trans ?_ ((lintegral_liminf_le (μ := marks (stdGaussian E) hg)
    (f := L) (u := atTop) hm).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun i =>
        b.conditional_bound hg hu hf z i 1).frequently))
  apply lintegral_mono_ae
  filter_upwards [hz] with m h
  have hL : Tendsto (fun i => L i m) atTop (nhds (f (Y m))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with i hi'
    simp only [L,hi',b.terminal_value]
  exact hL.liminf_eq.ge

theorem Initial.expect_le (ht : 0 ≤ T) (hf : Measurable f) :
    c.expect T f ≤ᵐ[b.phaseLaw] b.kernel γ f T := by
  have := c.probability
  let t := max T 0
  have hu : 0 ≤ t := le_max_right _ _
  let p := b.simulate (law volume b.U) (stdGaussian E) c.positive hu
  obtain ⟨hw,hi⟩ := b.initial_energy c.mass
  let r := p.complete hu c.dimension c.positive hw hi integral_id_stdGaussian (gaussian_speed E)
  have hfin : ∀ᵐ w ∂b.PacketLaw c.positive, ∀ᶠ i in atTop,
      b.atStep t i w = (c.read T w,0,r.N w) := r.finish
  filter_upwards [Measure.ae_ae_of_ae_prod hfin] with z hz
  have he : b.kernel γ f t z = b.kernel γ f T z := by rw [show t = T from max_eq_left ht]
  exact (b.conditional_fatou c.positive hu hf z (fun m => c.read T (z,m))
    (fun m => r.N (z,m)) hz).trans_eq he

theorem Initial.expect_mass (t : ℝ) (hf : Measurable f) :
    (∫⁻ z, c.expect t f z ∂b.phaseLaw) = ∫⁻ z, f z ∂b.phaseLaw := by
  have h := c.read_map t
  refine (lintegral_prod (μ := b.phaseLaw) (ν := marks (stdGaussian E) c.positive)
    _ (hf.comp h.measurable).aemeasurable).symm.trans ?_
  exact (lintegral_map hf h.measurable).symm.trans (by rw [h.map_eq])

theorem Initial.expect_eq (ht : 0 ≤ T) (hf : Measurable f)
    (hi : (∫⁻ z, f z ∂b.phaseLaw) ≠ ∞) :
    c.expect T f =ᵐ[b.phaseLaw] b.kernel γ f T := by
  have := c.probability
  apply ae_eq_of_ae_le_of_lintegral_le (c.expect_le ht hf)
    (by rw [c.expect_mass T hf]; exact hi) (b.kernel_meas γ hf T).aemeasurable
  rw [c.expect_mass T hf]
  exact b.kernel_mass c.positive ht hf hi

theorem Initial.expect_comp {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : Measurable f)
    (hi : (∫⁻ z, f z ∂b.phaseLaw) ≠ ∞) :
    c.expect (s+t) f =ᵐ[b.phaseLaw] c.expect s (c.expect t f) := by
  have := c.probability
  have hme : Measurable (c.expect t f) :=
    (hf.comp (c.read_map t).measurable).lintegral_prod_right'
  have he := c.expect_eq ht hf hi
  have he' : c.expect s (c.expect t f) =ᵐ[b.phaseLaw] c.expect s (b.kernel γ f t) := by
    have hu := (c.read_map s).quasiMeasurePreserving.ae he
    filter_upwards [Measure.ae_ae_of_ae_prod hu] with z hz
    exact lintegral_congr_ae hz

  have hk := b.kernel_meas γ hf t
  have hk' : (∫⁻ z, b.kernel γ f t z ∂b.phaseLaw) ≠ ∞ :=
    (lt_of_le_of_lt (b.kernel_mass c.positive ht hf hi) (lt_top_iff_ne_top.mpr hi)).ne
  have hm : Measurable (c.expect s (c.expect t f)) :=
    (hme.comp (c.read_map s).measurable).lintegral_prod_right'
  apply ae_eq_of_ae_le_of_lintegral_le _
    (by rw [c.expect_mass _ hf]; exact hi) hm.aemeasurable
  · rw [c.expect_mass _ hme,c.expect_mass _ hf,c.expect_mass _ hf]
  filter_upwards [c.expect_le (add_nonneg hs ht) hf,he'.trans (c.expect_eq hs hk hk')] with z hz hz'
  exact hz.trans ((b.kernel_cut hs ht γ f z).trans_eq hz'.symm)

end BPS.Blocks
