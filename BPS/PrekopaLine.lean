module

public import BPS.Interpolation
public import Mathlib.MeasureTheory.Integral.Layercake

/-! One-dimensional Brunn–Minkowski and the layer step of Prékopa–Leindler. -/

public section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace BPS.PL


theorem image_add (A : Set ℝ) (t : ℝ) :
    volume ((fun r => r+t) '' A) = volume A := by
  have he : (fun r => r+t) '' A = (fun r => r + -t) ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨r,hr,rfl⟩
      simpa using hr
    intro hz
    exact ⟨z + -t,hz,by simp⟩
  rw [he]
  exact (measurePreserving_add_right volume (-t)).measure_preimage_emb
    (Homeomorph.addRight (-t)).measurableEmbedding _

theorem compact_sum {A B C : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (h₁ : A.Nonempty) (h₂ : B.Nonempty) (h : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C) :
    volume A + volume B ≤ volume C := by
  obtain ⟨x,hx,hx'⟩ := hA.exists_isMaxOn h₁ continuousOn_id
  obtain ⟨y,hy,hy'⟩ := hB.exists_isMinOn h₂ continuousOn_id
  let R := (fun r => r+y) '' A
  let S := (fun r => r+x) '' B
  have hr : R ∪ S ⊆ C := by
    rintro _ (⟨r,h₀,rfl⟩ | ⟨r,h₀,rfl⟩)
    · exact h r h₀ y hy
    simpa only [add_comm] using h x hx r h₀
  have hd : AEDisjoint volume R S := by
    apply measure_mono_null _ (measure_singleton (x+y))
    rintro _ ⟨⟨u,hu,rfl⟩,v,hv,he⟩
    change v + x = u + y at he
    have hux : u ≤ x := hx' hu
    have hyv : y ≤ v := hy' hv
    exact mem_singleton_iff.mpr (by dsimp only; linarith)
  have hs : MeasurableSet S :=
    (hB.image (continuous_id.add continuous_const)).measurableSet
  have hm := measure_mono (μ := volume) hr
  rw [measure_union₀ hs.nullMeasurableSet hd] at hm
  simpa only [R,S,image_add] using hm

open scoped Pointwise in
theorem weighted_sum {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h₁ : A.Nonempty) (h₂ : B.Nonempty) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ x ∈ A, ∀ y ∈ B, a*x + c*y ∈ C) :
    ENNReal.ofReal a * volume A + ENNReal.ofReal c * volume B ≤ volume C := by
  have he (r : ℝ≥0∞) (s : Set ℝ) (s₁ : MeasurableSet s) (s₂ : s.Nonempty)
      (q t : ℝ≥0∞) (h₀ : ∀ K ⊆ s, IsCompact K → K.Nonempty → r * volume K + q ≤ t) :
      r * volume s + q ≤ t := by
    rw [s₁.measure_eq_iSup_isCompact volume]
    simp_rw [ENNReal.mul_iSup]
    let L := {K : Set ℝ // K ⊆ s ∧ IsCompact K ∧ K.Nonempty}
    have : Nonempty L := by
      obtain ⟨x,hx⟩ := s₂
      exact ⟨⟨{x},singleton_subset_iff.mpr hx,isCompact_singleton,singleton_nonempty _⟩⟩
    refine le_trans (b := (⨆ K : L, r * volume K.val) + q) (add_le_add_left ?_ _) ?_
    · refine iSup_le fun K => iSup_le fun hK => iSup_le fun hK' => ?_
      obtain ⟨x,hx⟩ := s₂
      exact (mul_le_mul_of_nonneg_left (measure_mono (subset_insert x K)) bot_le).trans
        (le_iSup (fun K : L => r * volume K.val)
          ⟨insert x K,insert_subset hx hK,hK'.insert x,insert_nonempty _ _⟩)
    rw [ENNReal.iSup_add]
    exact iSup_le fun K => h₀ _ K.property.1 K.property.2.1 K.property.2.2
  apply he _ _ hA h₁
  intro U hu hU nu
  rw [add_comm]
  apply he _ _ hB h₂
  intro V hv hV nv
  rw [add_comm]
  have hs (r : ℝ) (hr : 0 ≤ r) (K : Set ℝ) :
      volume (r • K) = ENNReal.ofReal r * volume K := by
    rw [Measure.addHaar_smul]
    simp [abs_of_nonneg hr]
  rw [← hs a ha,← hs c hc]
  refine compact_sum (hU.smul a) (hV.smul c) (nu.smul_set) (nv.smul_set) ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact h x (hu hx) y (hv hy)


theorem level_meas (f : ℝ → ℝ) :
    Measurable (fun t => volume {x | t < f x}) := by
  apply Antitone.measurable
  intro x y h
  exact measure_mono fun z hz => lt_of_le_of_lt h hz

theorem layer {f g h : ℝ → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (mf : Measurable f) (mg : Measurable g)
    (if' : Integrable f) (ig : Integrable g) (ih : Integrable h)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) (nh : ∀ x, 0 ≤ h x)
    (bf : ∀ x, f x ≤ 1) (bg : ∀ x, g x ≤ 1)
    (pf : ∀ t, t < 1 → ∃ x, t < f x) (pg : ∀ t, t < 1 → ∃ x, t < g x)
    (hh : ∀ t, 0 < t → ∀ x y, t < f x → t < g y → t ≤ h (a*x + c*y)) :
    a * (∫ x, f x) + c * (∫ x, g x) ≤ ∫ x, h x := by
  have nnf := ae_of_all volume nf
  have nng := ae_of_all volume ng
  have nnh := ae_of_all volume nh
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg nh)).mp
  rw [ENNReal.ofReal_add (mul_nonneg ha (integral_nonneg nf)) (mul_nonneg hc (integral_nonneg ng)),
    ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hc,ofReal_integral_eq_lintegral_ofReal if' nnf,
    ofReal_integral_eq_lintegral_ofReal ig nng,ofReal_integral_eq_lintegral_ofReal ih nnh,
    lintegral_eq_lintegral_meas_lt volume nnf mf.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume nng mg.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume nnh ih.aemeasurable,
    ← lintegral_const_mul _ (level_meas f),← lintegral_const_mul _ (level_meas g),
    ← lintegral_add_left (show Measurable (fun t => ENNReal.ofReal a * volume {x | t < f x}) from measurable_const.mul (level_meas f))]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  by_cases h₁ : t < 1
  · refine weighted_sum (measurableSet_lt measurable_const mf) (measurableSet_lt measurable_const mg)
      (pf t h₁) (pg t h₁) ha hc ?_
    intro x hx y hy
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hx hy)
    exact hr.trans_le (hh r (lt_trans ht hr) x y (lt_min_iff.mp hr').1 (lt_min_iff.mp hr').2)
  have hf : {x | t < f x} = ∅ := eq_empty_of_forall_notMem fun x h => h₁ (lt_of_lt_of_le h (bf x))
  have hg : {x | t < g x} = ∅ := eq_empty_of_forall_notMem fun x h => h₁ (lt_of_lt_of_le h (bg x))
  simp [hf,hg]


section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

structure Bounded (f : E → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  bd : BddAbove (range f)
  supp : HasCompactSupport f

@[expose] def Holds (μ : Measure E) : Prop :=
  ∀ (f g h : E → ℝ) (a c : ℝ), 0 ≤ a → 0 ≤ c → a+c = 1 →
    Bounded f → Bounded g → Bounded h →
    0 < (∫ x, f x ∂μ) → 0 < (∫ x, g x ∂μ) →
    (∀ x y, 0 < f x → 0 < g y →
      exp (a*log (f x) + c*log (g y)) ≤ h (a • x + c • y)) →
    exp (a*log (∫ x, f x ∂μ) + c*log (∫ x, g x ∂μ)) ≤ ∫ x, h x ∂μ

variable {f : E → ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Bounded.integrable (hf : Bounded f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := hf.bd
  have hk := hf.supp.isCompact
  have hi : IntegrableOn (fun _ : E => C) (tsupport f) μ :=
    integrableOn_const (hk.measure_lt_top (μ := μ)).ne
  refine ((integrable_indicator_iff hk.measurableSet).mpr hi).mono' hf.meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (hf.nn x)]
  by_cases h : x ∈ tsupport f
  · rw [indicator_of_mem h]
    exact hC (mem_range_self x)
  rw [indicator_of_notMem h,image_eq_zero_of_notMem_tsupport h]

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Bounded.normal (hf : Bounded f) (h : 0 < ∫ x, f x ∂μ) :
    ∃ A : ℝ, 0 < A ∧ (∀ x, f x / A ≤ 1) ∧ ∀ t, t < 1 → ∃ x, t < f x / A := by
  let A := sSup (range f)
  have hu (x) : f x ≤ A := le_csSup hf.bd (mem_range_self _)
  have hp : 0 < A := by
    by_contra! h₁
    have he : f = fun _ => 0 := funext fun x => le_antisymm ((hu x).trans h₁) (hf.nn x)
    simp [he] at h
  refine ⟨A,hp,fun x => (div_le_one hp).mpr (hu x),?_⟩
  intro t ht
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := (lt_csSup_iff hf.bd (range_nonempty _)).mp
    (show t*A < A by simpa using mul_lt_mul_of_pos_right ht hp)
  exact ⟨x,(lt_div_iff₀ hp).mpr hx⟩
end

theorem line : Holds (volume : Measure ℝ) := by
  intro f g h a c ha hc hac hf hg hh pf pg hm
  obtain ⟨A,hA,bf,qf⟩ := hf.normal pf
  obtain ⟨B,hB,bg,qg⟩ := hg.normal pg
  let R := exp (a*log A + c*log B)
  have hR : 0 < R := exp_pos _
  have hx (t x y : ℝ) (ht : 0 < t) (htx : t < f x/A) (hty : t < g y/B) :
      t ≤ h (a*x + c*y)/R := by
    have hu := (lt_div_iff₀ hA).mp htx
    have hv := (lt_div_iff₀ hB).mp hty
    rw [le_div_iff₀ hR]
    refine le_trans ?_ (hm x y ((mul_pos ht hA).trans hu) ((mul_pos ht hB).trans hv))
    have hu' := log_le_log (mul_pos ht hA) hu.le
    have hv' := log_le_log (mul_pos ht hB) hv.le
    rw [log_mul ht.ne' hA.ne'] at hu'
    rw [log_mul ht.ne' hB.ne'] at hv'
    unfold R
    rw [← exp_log ht,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hu' ha,mul_le_mul_of_nonneg_left hv' hc,
      congrArg (fun r => r * log t) hac]
  have hl := layer ha hc (hf.meas.div_const A) (hg.meas.div_const B)
    (hf.integrable.div_const A) (hg.integrable.div_const B) (hh.integrable.div_const R)
    (fun x => div_nonneg (hf.nn x) hA.le) (fun x => div_nonneg (hg.nn x) hB.le)
    (fun x => div_nonneg (hh.nn x) hR.le) bf bg qf qg (fun t ht x y => hx t x y ht)
  simp only [integral_div] at hl
  have he := convexOn_exp.2 (mem_univ (log ((∫ x, f x)/A))) (mem_univ (log ((∫ x, g x)/B))) ha hc hac
  simp only [smul_eq_mul,exp_log (div_pos pf hA),exp_log (div_pos pg hB)] at he
  refine le_trans ?_ ((le_div_iff₀ hR).mp (he.trans hl))
  unfold R
  rw [← exp_add,log_div pf.ne' hA.ne',log_div pg.ne' hB.ne']
  exact le_of_eq (congrArg exp (by ring))

end BPS.PL
