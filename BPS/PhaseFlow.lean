module

public import BPS.Flow

/-! The phase density on the actual stationary tape, in physical time. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Flow Weighted

/-- Facts obtained before the decay argument. The input is constructed
from the geometric and warm-start assumptions in Theorem21. -/
structure Initial (b : Blocks E D) (ρ : Measure E) (γ : ℝ) : Prop where
  positive : 0 < γ
  mass : 0 < ∫ x, b.U x
  dimension : 0 < (Module.finrank ℝ E : ℝ)
  probability : IsProbabilityMeasure (law volume b.U)
  ac : ρ ≪ law volume b.U
  finite : Integrable (fun x => (ρ.rnDeriv (law volume b.U) x).toReal) ρ

omit [CompleteSpace D] in
theorem position_map : MeasurePreserving (Prod.fst : Phase E → E) b.phaseLaw (law volume b.U) :=
  ⟨measurable_fst,by rw [phaseLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩

omit [CompleteSpace D] in
theorem velocity_map : MeasurePreserving flipV b.phaseLaw b.phaseLaw := by
  let L := LinearIsometryEquiv.neg ℝ (E := E)
  refine ⟨by unfold flipV; fun_prop,?_⟩
  have he := Measure.map_prod_map (law volume b.U) (stdGaussian E) measurable_id L.continuous.measurable
  rw [Measure.map_id,stdGaussian_map] at he
  exact he.symm

noncomputable abbrev PacketLaw (b : Blocks E D) (hg : 0 < γ) :=
  b.phaseLaw.prod (marks (stdGaussian E) hg)

omit [CompleteSpace D] in
theorem start_map (hg : 0 < γ) :
    MeasurePreserving (Prod.fst : Tape E → Phase E) (b.PacketLaw hg) b.phaseLaw :=
  ⟨measurable_fst,by rw [PacketLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩

variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] (c : b.Initial ρ γ)

@[expose] noncomputable def Initial.read (c : b.Initial ρ γ) (t : ℝ) (w : Tape E) :=
  ((b.simulate ρ (stdGaussian E) c.positive (le_max_right t 0)).last w).1

theorem Initial.read_map (t : ℝ) :
    MeasurePreserving (c.read t) (b.PacketLaw c.positive) b.phaseLaw := by
  have := c.probability
  exact ⟨(b.simulate ρ (stdGaussian E) c.positive (le_max_right t 0)).meas_last.fst,
    b.invariant ρ c.positive (le_max_right t 0) c.mass c.dimension⟩

theorem Initial.read_zero : c.read 0 = Prod.fst := by
  funext w
  let p := b.simulate ρ (stdGaussian E) c.positive (le_max_right (0:ℝ) 0)
  have he (i) : p.state i w = (w.1,0,0) := by
    change b.atStep (max (0:ℝ) 0) i w = _
    induction i with
    | zero => simp [atStep]
    | succ i ih => rw [atStep,ih]; simp [stepState]
  exact congrArg Prod.fst (he _)

@[expose] noncomputable def Initial.evolve (c : b.Initial ρ γ) (t : ℝ) :
    Space b.phaseLaw →L[ℝ] Space b.phaseLaw :=
  (push (c.read_map t)).comp (lift (b.start_map c.positive)).toContinuousLinearMap

theorem Initial.evolve_zero (g : Space b.phaseLaw) : c.evolve 0 g = g := by
  have he : push (c.read_map 0) = push (b.start_map c.positive) := by
    congr 1
    exact c.read_zero
  rw [Initial.evolve,he]
  exact push_lift _ _

theorem Initial.contraction (t : ℝ) (g : Space b.phaseLaw) : ‖c.evolve t g‖ ≤ ‖g‖ :=
  (contract (c.read_map t) (lift (b.start_map c.positive) g)).trans_eq (LinearIsometry.norm_map _ _)

@[expose] noncomputable def Initial.base (c : b.Initial ρ γ) : Space (law volume b.U) :=
  let _ := c.probability
  seed c.ac c.finite

@[expose] noncomputable def Initial.psi (c : b.Initial ρ γ) (t : ℝ) : Space b.phaseLaw :=
  c.evolve t (lift b.position_map c.base)

@[expose] noncomputable def Initial.avg (c : b.Initial ρ γ) (t : ℝ) : Space (law volume b.U) :=
  push b.position_map (c.psi t)

theorem Initial.avg_zero : c.avg 0 = c.base := by
  rw [Initial.avg,Initial.psi,c.evolve_zero,push_lift]

theorem Initial.start_norm :
    ‖c.avg 0‖^2 = (∫ x, (ρ.rnDeriv (law volume b.U) x).toReal ∂ρ) - 1 := by
  have := c.probability
  rw [c.avg_zero]
  exact seed_norm c.ac c.finite

theorem Initial.flip_start : lift b.velocity_map (c.psi 0) = c.psi 0 := by
  rw [Initial.psi,c.evolve_zero]
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ c.base) =
    Lp.compMeasurePreserving _ _ c.base
  rw [← Lp.compMeasurePreserving_comp_apply]
  rfl

omit [CompleteSpace D] in
theorem Initial.change_tape :
    tape ρ (stdGaussian E) c.positive =
    (b.PacketLaw c.positive).withDensity
      (fun w => ρ.rnDeriv (law volume b.U) w.1.1) := by
  have := c.probability
  have hm := Measure.measurable_rnDeriv ρ (law volume b.U)
  rw [PacketLaw,phaseLaw,← prod_withDensity_left
    (show Measurable (fun z : Phase E => ρ.rnDeriv (law volume b.U) z.1) from hm.comp measurable_fst),
    ← prod_withDensity_left hm,Measure.withDensity_rnDeriv_eq ρ _ c.ac]
  rfl

omit [CompleteSpace D] in
theorem Initial.tape_error :
    ⇑(lift (b.start_map c.positive) (lift b.position_map c.base)) =ᵐ[b.PacketLaw c.positive]
      fun w => ((tape ρ (stdGaussian E) c.positive).rnDeriv (b.PacketLaw c.positive) w).toReal - 1 := by
  have := c.probability
  have hm : Measurable (fun w : Tape E => ρ.rnDeriv (law volume b.U) w.1.1) :=
    (Measure.measurable_rnDeriv _ _).comp measurable_fst.fst
  have he : ⇑c.base =ᵐ[law volume b.U] Endpoint.error ρ (law volume b.U) :=
    (seed_mem c.ac c.finite).coeFn_toLp
  have hs := b.start_map c.positive
  rw [c.change_tape]
  filter_upwards [Lp.coeFn_compMeasurePreserving (lift b.position_map c.base) hs,
    hs.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving c.base b.position_map),
    hs.quasiMeasurePreserving.ae (b.position_map.quasiMeasurePreserving.ae he),
    Measure.rnDeriv_withDensity (b.PacketLaw c.positive) hm] with w h1 h2 h3 h4
  rw [h4]
  exact h1.trans (h2.trans h3)

theorem Initial.avg_law (t : ℝ) :
    ⇑(c.avg t) =ᵐ[law volume b.U] Endpoint.error
      ((tape ρ (stdGaussian E) c.positive).map (Prod.fst ∘ c.read t)) (law volume b.U) := by
  have := c.probability
  let Q := tape ρ (stdGaussian E) c.positive
  have ha : Q ≪ b.PacketLaw c.positive := by
    unfold Q
    rw [c.change_tape]
    exact withDensity_absolutelyContinuous _ _
  have hu : IsProbabilityMeasure (Q.map (c.read t)) :=
    (Measure.isProbabilityMeasure_map_iff (c.read_map t).measurable.aemeasurable).mpr inferInstance
  have hr : Q.map (c.read t) ≪ b.phaseLaw := by
    have h := ha.map (c.read_map t).measurable
    rwa [(c.read_map t).map_eq] at h
  have he := push_error (c.read_map t) ha c.tape_error
  rw [← Measure.map_map measurable_fst (c.read_map t).measurable]
  exact push_error b.position_map hr he

theorem Initial.avg_norm (t : ℝ) :
    ‖c.avg t‖^2 = ∫ x, Endpoint.error
      ((tape ρ (stdGaussian E) c.positive).map (Prod.fst ∘ c.read t)) (law volume b.U) x ^ 2
      ∂law volume b.U := by
  rw [square]
  apply integral_congr_ae
  filter_upwards [c.avg_law t] with x hx
  simp only [hx]

end BPS.Blocks
