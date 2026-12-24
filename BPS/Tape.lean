module

public import BPS.StepLaw

/-! A product tape. One initial pair followed by one independent packet of
marks per event. Only the law of the first coordinate changes with ρ. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D) (ρ G : Measure E) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure G] {γ : ℝ}

abbrev Tape (E : Type*) := (E × E) × (ℕ → Draw E)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem draws_prob (hg : 0 < γ) : IsProbabilityMeasure (draws G γ) := by
  have := isProbabilityMeasure_expMeasure hg
  have := isProbabilityMeasure_expMeasure (zero_lt_one : (0:ℝ) < 1)
  unfold draws
  infer_instance

@[expose] noncomputable def marks (hg : 0 < γ) : Measure (ℕ → Draw E) :=
  let _ := draws_prob G hg
  Measure.infinitePi (fun _ : ℕ => draws G γ)

instance marks_probability (hg : 0 < γ) : IsProbabilityMeasure (marks G hg) := by
  let _ := draws_prob G hg
  unfold marks
  infer_instance

@[expose] noncomputable def tape (hg : 0 < γ) : Measure (Tape E) :=
  (ρ.prod G).prod (marks G hg)

instance tape_probability (hg : 0 < γ) : IsProbabilityMeasure (tape ρ G hg) := by
  unfold tape
  infer_instance

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem tape_law (hg : 0 < γ) (i : ℕ) : (marks G hg).map (fun w => w i) = draws G γ := by
  let _ := draws_prob G hg
  exact Measure.infinitePi_map_eval (fun _ : ℕ => draws G γ) i

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem tape_indep (hg : 0 < γ) : iIndepFun (fun i (w : ℕ → Draw E) => w i) (marks G hg) := by
  let _ := draws_prob G hg
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
  change (marks G hg).map id = _
  rw [Measure.map_id]
  simp_rw [tape_law G hg]
  rfl

theorem independent_start {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (P : Measure A) [IsProbabilityMeasure P]
    {Q : Measure X} [IsProbabilityMeasure Q] {f : X → Y} {g : X → Z}
    (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g Q) :
    IndepFun (fun p : A × X => (p.1,f p.2)) (fun p => g p.2) (P.prod Q) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  have hl : (P.prod Q).map (fun p => (p.1,f p.2)) = P.prod (Q.map f) := by
    simpa [Prod.map_def] using (Measure.map_prod_map P Q measurable_id hf).symm
  have hr : (P.prod Q).map (fun p => g p.2) = Q.map g := by
    change (P.prod Q).map (g ∘ Prod.snd) = _
    rw [← Measure.map_map hg measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
  rw [hl,hr,← MeasurableEquiv.prodAssoc.map_measurableEquiv_injective.eq_iff,
    Measure.prodAssoc_prod,← hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.map_map MeasurableEquiv.prodAssoc.measurable (by fun_prop)]
  change (P.prod Q).map (fun p => (p.1,f p.2,g p.2)) = _
  simpa [Prod.map_def,Function.comp_def] using
    (Measure.map_prod_map P Q measurable_id (hf.prodMk hg)).symm

@[expose] noncomputable def atStep (T : ℝ) : ℕ → Tape E → Record E
  | 0, w => (w.1,T,0)
  | i+1, w => b.stepState (atStep T i w) (w.2 i)

theorem measurable_atStep (T : ℝ) (i : ℕ) : Measurable (b.atStep T i) := by
  induction i with
  | zero => exact measurable_fst.prodMk (measurable_const.prodMk measurable_const)
  | succ i ih => exact b.meas_stepState.comp (ih.prodMk ((measurable_pi_apply i).comp measurable_snd))

omit [MeasurableSpace E] [BorelSpace E] in
theorem depends_on (T : ℝ) (i : ℕ) (w u : Tape E) (h : w.1 = u.1)
    (he : ∀ j < i, w.2 j = u.2 j) : b.atStep T i w = b.atStep T i u := by
  induction i with
  | zero => simp [atStep,h]
  | succ i ih =>
    rw [atStep,atStep,he i (Nat.lt_succ_self _),ih (fun j hj => he j (Nat.lt_succ_of_lt hj))]

theorem fresh (hg : 0 < γ) (T : ℝ) (i : ℕ) :
    IndepFun (b.atStep T i) (fun w => w.2 i) (tape ρ G hg) := by
  let R := Finset.range i
  let U : Finset ℕ := {i}
  have hi := (tape_indep G hg).indepFun_finset R U (by simp [R,U])
    (fun j => measurable_pi_apply j)
  let fill : (R → Draw E) → ℕ → Draw E := fun x j => if h : j ∈ R then x ⟨j,h⟩ else 0
  have hm : Measurable fill := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ R
    · simpa only [fill,hj,↓reduceDIte] using
        (measurable_pi_apply (X := fun _ : R => Draw E) (⟨j,hj⟩ : R))
    simp only [fill,hj,↓reduceDIte]
    exact measurable_const
  let H := fun p : (E × E) × (R → Draw E) => b.atStep T i (p.1,fill p.2)
  have he : H ∘ (fun w : Tape E => (w.1,fun j : R => w.2 j)) = b.atStep T i := by
    funext w
    refine b.depends_on T i (w.1,fill (fun j : R => w.2 j)) w rfl ?_
    intro j hj
    have h : j ∈ R := Finset.mem_range.mpr hj
    simp [fill,h]
  have hx := independent_start (ρ.prod G) (by fun_prop) (by fun_prop) hi
  rw [← he]
  exact hx.comp ((b.measurable_atStep T i).comp (measurable_fst.prodMk (hm.comp measurable_snd)))
    (measurable_pi_apply (⟨i,by simp [U]⟩ : U))

@[expose] noncomputable def simulate (hg : 0 < γ) {T : ℝ} (ht : 0 ≤ T) :
    b.Stages (tape ρ G hg) ρ G γ T where
  state := b.atStep T
  meas := b.measurable_atStep T
  rem := by
    rintro (_|i)
    · exact ae_of_all _ fun _ => ht
    exact ae_of_all _ fun _ => (b.advance _ _).1
  move := fun _ => ae_of_all _ fun _ => (b.advance _ _).2
  start := by
    change (tape ρ G hg).map ((fun z : E × E => (z,T,(0:ℕ))) ∘ Prod.fst) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst,tape,Measure.map_fst_prod,measure_univ,one_smul]
  law := by
    intro F J hf i
    let Y := fun w : Tape E => w.2 i
    have hy : Measurable Y := (measurable_pi_apply i).comp measurable_snd
    have hm := b.measurable_atStep T i
    have hi := (b.fresh ρ G hg T i).map_prod_eq_prod_map_map hm.aemeasurable hy.aemeasurable
    have := draws_prob G hg
    have hu : (tape ρ G hg).map Y = draws G γ := by
      change (tape ρ G hg).map ((fun w => w i) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd,tape,Measure.map_snd_prod,
        measure_univ,one_smul,tape_law]
    rw [hu] at hi
    let U := fun z : Record E × Draw E => ENNReal.ofReal (score F (b.stepState z.1 z.2))
    have hU : Measurable U := hf.meas.ennreal_ofReal.comp b.meas_stepState
    change (∫⁻ w, U (b.atStep T i w,Y w) ∂tape ρ G hg) = _
    rw [← lintegral_map hU (hm.prodMk hy),hi,lintegral_prod _ hU.aemeasurable,
      lintegral_map hU.lintegral_prod_right' hm]
    apply lintegral_congr
    intro w
    exact hf.law hg _ (by cases i with
      | zero => exact ht
      | succ i => exact (b.advance _ _).1)

end BPS.Blocks
