module

public import BPS.PrekopaLine

/-! Tensorization and linear transport of the bounded integral comparison. -/

public section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace BPS.PL


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ F] {ν : Measure F} [ν.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [BorelSpace E] [BorelSpace F] in
theorem Bounded.slice {f : E × F → ℝ} (hf : Bounded f) (x : E) :
    Bounded (fun y => f (x,y)) := by
  refine ⟨hf.meas.comp (measurable_const.prodMk measurable_id),fun _ => hf.nn _,?_,?_⟩
  · exact hf.bd.mono (by rintro _ ⟨y,rfl⟩; exact mem_range_self (x,y))
  apply HasCompactSupport.of_support_subset_isCompact (hf.supp.isCompact.image continuous_snd)
  intro v h
  exact ⟨(x,v),subset_closure h,rfl⟩

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Bounded.marginal {f : E × F → ℝ} (hf : Bounded f) :
    Bounded (fun x => ∫ y, f (x,y) ∂ν) := by
  refine ⟨hf.meas.stronglyMeasurable.integral_prod_right'.measurable,
    fun x => integral_nonneg (fun y => hf.nn _),?_,?_⟩
  · obtain ⟨C,hC⟩ := hf.bd
    let K := Prod.snd '' tsupport f
    have hk : IsCompact K := hf.supp.isCompact.image continuous_snd
    refine ⟨∫ _ in K, C ∂ν,?_⟩
    rintro _ ⟨x,rfl⟩
    have h (y) (hy : y ∉ K) : f (x,y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(x,y),h,rfl⟩)
    dsimp only
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h]
    exact integral_mono (hf.slice x).integrable.integrableOn
      (integrableOn_const (hk.measure_lt_top (μ := ν)).ne) (fun y => hC (mem_range_self _))
  apply HasCompactSupport.of_support_subset_isCompact (hf.supp.isCompact.image continuous_fst)
  intro x hx
  by_contra hz
  have he (y) : f (x,y) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz ⟨(x,y),h,rfl⟩)
  exact hx (by simp [he])

theorem tensor (hμ : Holds μ) (hν : Holds ν) : Holds (μ.prod ν) := by
  intro f g h a c ha hc hac hf hg hh pf pg hm
  rw [integral_prod _ hf.integrable] at pf ⊢
  rw [integral_prod _ hg.integrable] at pg ⊢
  rw [integral_prod _ hh.integrable]
  refine hμ _ _ _ a c ha hc hac hf.marginal hg.marginal hh.marginal pf pg ?_
  intro x y hx hy
  refine hν _ _ _ a c ha hc hac (hf.slice x) (hg.slice y) (hh.slice _) hx hy ?_
  exact fun z w hz hw => hm (x,z) (y,w) hz hw


theorem scale_formula {a c r x y : ℝ} (hac : a+c = 1) (hr : 0 < r)
    (hx : 0 < x) (hy : 0 < y) :
    exp (a*log (r*x) + c*log (r*y)) = r*exp (a*log x+c*log y) := by
  rw [log_mul hr.ne' hx.ne',log_mul hr.ne' hy.ne',
    show a*(log r+log x)+c*(log r+log y) = log r+(a*log x+c*log y) by
      linarith only [congrArg (fun z => z * log r) hac],exp_add,exp_log hr]

omit [FiniteDimensional ℝ E] in
theorem pull (L : E ≃L[ℝ] F) (hμ : Holds μ) : Holds ν := by
  have he : (μ.map L).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map μ L.toLinearEquiv.toAddMonoidHom L.continuous L.surjective
      L.toHomeomorph.toCocompactMap.cocompact_tendsto'
  let r := (μ.map L).addHaarScalarFactor ν
  have hr : 0 < (r:ℝ) := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hs : μ.map L = r • ν := Measure.isAddLeftInvariant_eq_smul _ _
  have step (f : F → ℝ) (hf : Bounded f) :
      Bounded (fun x => f (L x)) ∧ (∫ x, f (L x) ∂μ) = r * ∫ y, f y ∂ν := by
    refine ⟨⟨hf.meas.comp L.continuous.measurable,fun x => hf.nn _,?_,?_⟩,?_⟩
    · exact hf.bd.mono (by rintro _ ⟨x,rfl⟩; exact mem_range_self _)
    · apply HasCompactSupport.of_support_subset_isCompact (hf.supp.isCompact.image L.symm.continuous)
      intro x hx
      exact ⟨L x,subset_closure hx,L.symm_apply_apply x⟩
    rw [← integral_map L.continuous.measurable.aemeasurable hf.meas.aestronglyMeasurable,hs,
      integral_smul_nnreal_measure]
    rfl
  intro f g h a c ha hc hac hf hg hh pf pg hm
  obtain ⟨bf,ef⟩ := step f hf
  obtain ⟨bg,eg⟩ := step g hg
  obtain ⟨bh,eh⟩ := step h hh
  have h₁ := hμ _ _ _ a c ha hc hac bf bg bh
    (ef.symm ▸ mul_pos hr pf) (eg.symm ▸ mul_pos hr pg)
    (fun x y hx hy => by rw [map_add,map_smul,map_smul]; exact hm _ _ hx hy)
  rw [ef,eg,eh,scale_formula hac hr pf pg] at h₁
  exact le_of_mul_le_mul_left h₁ hr


omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem trivial_dim [Subsingleton E] : Holds μ := by
  have hi (f : E → ℝ) : (∫ x, f x ∂μ) = μ.real univ * f 0 := by
    have he : f = fun _ => f 0 := funext fun _ => congrArg f (Subsingleton.elim _ _)
    conv_lhs => rw [he,integral_const,smul_eq_mul]
  intro f g h a c ha hc hac hf hg hh pf pg hm
  rw [hi] at pf pg
  have hp : 0 < μ.real univ := pos_of_mul_pos_left pf (hf.nn 0)
  have hx := pos_of_mul_pos_right pf hp.le
  have hy := pos_of_mul_pos_right pg hp.le
  rw [hi,hi,hi,scale_formula hac hp hx hy]
  exact mul_le_mul_of_nonneg_left (by simpa using hm 0 0 hx hy) hp.le

theorem fin_space (n : ℕ) : Holds (volume : Measure (Fin n → ℝ)) := by
  induction n with
  | zero => exact trivial_dim
  | succ n ih =>
    have he : Module.finrank ℝ ((Fin n → ℝ) × ℝ) = Module.finrank ℝ (Fin (n+1) → ℝ) := by
      simp [Module.finrank_prod]
    exact pull (ContinuousLinearEquiv.ofFinrankEq he) (tensor ih line)

theorem bounded : Holds μ := by
  have he : Module.finrank ℝ (Fin (Module.finrank ℝ E) → ℝ) = Module.finrank ℝ E := by simp
  exact pull (ContinuousLinearEquiv.ofFinrankEq he) (fin_space _)

end BPS.PL
