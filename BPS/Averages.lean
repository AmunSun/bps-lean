module

public import BPS.Continuity
public import BPS.Orbit

/-! Time averages on an auxiliary unit interval. No additional draw in Algorithm 1. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Flow Weighted Filter
open scoped Topology

variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] (c : b.Initial ρ γ)

theorem Initial.joint_read : Measurable (Function.uncurry c.read) := by
  classical
  let p := fun t => b.simulate ρ (stdGaussian E) c.positive (le_max_right t 0)
  let X := fun i (z : ℝ × Tape E) => (p z.1).state i z.2
  have hm (i : ℕ) : Measurable (X i) := by
    induction i with
    | zero =>
      exact measurable_snd.fst.prodMk
        ((measurable_fst.max measurable_const).prodMk measurable_const)
    | succ i ih =>
      exact b.meas_stepState.comp
        (ih.prodMk ((measurable_pi_apply i).comp measurable_snd.snd))
  have ha (i) : MeasurableSet {z | (X i z).2.1 = 0} :=
    measurableSet_eq_fun (hm i).snd.fst measurable_const
  have he : MeasurableSet {z | ∃ i, (X i z).2.1 = 0} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion ha
  let P := fun i (z : ℝ × Tape E) => (p z.1).done i z.2
  have hd (i) : MeasurableSet {z | P i z} := by
    unfold P Stages.done
    simp only [imp_iff_not_or,ofPred_or]
    exact he.compl.union (ha i)
  exact (Measurable.find hm (p := P) hd (fun z => (p z.1).exists_done z.2)).fst

noncomputable abbrev AverageLaw (b : Blocks E D) (hg : 0 < γ) :=
  Stream.uniform.prod (b.PacketLaw hg)

@[expose] noncomputable def Initial.timed (c : b.Initial ρ γ) (δ : ℝ) (z : ℝ × Tape E) :=
  c.read (δ*z.1) z.2

theorem Initial.timed_map (δ : ℝ) :
    MeasurePreserving (c.timed δ) (b.AverageLaw c.positive) b.phaseLaw := by
  have := c.probability
  have hm : Measurable (c.timed δ) := c.joint_read.comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  refine ⟨hm,?_⟩
  ext A ha
  rw [Measure.map_apply hm ha,AverageLaw,Measure.prod_apply (hm ha)]
  have he (u : ℝ) : b.PacketLaw c.positive (Prod.mk u ⁻¹' (c.timed δ ⁻¹' A)) = b.phaseLaw A :=
    (c.read_map (δ*u)).measure_preimage ha.nullMeasurableSet
  simp_rw [he]
  simp

omit [CompleteSpace D] [IsProbabilityMeasure ρ] in
theorem Initial.avg_start :
    MeasurePreserving (fun z : ℝ × Tape E => z.2.1) (b.AverageLaw c.positive) b.phaseLaw := by
  have := c.probability
  refine (b.start_map c.positive).comp ⟨measurable_snd,?_⟩
  rw [AverageLaw,Measure.map_snd_prod,measure_univ,one_smul]

@[expose] noncomputable def Initial.mean (c : b.Initial ρ γ) (δ : ℝ) (g : b.VelL) :=
  push (c.timed_map δ) (lift c.avg_start g)

theorem Initial.mean_limit (g : b.VelL) :
    Tendsto (fun δ => c.mean δ g) (𝓝 0) (𝓝 g) := by
  have := c.probability
  apply push_limit c.timed_map c.avg_start
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae c.read_limit] with z hz
  exact hz.comp (show Tendsto (fun δ : ℝ => δ*z.1) (𝓝 0) (𝓝 0) by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).mul_const z.1)

theorem Initial.mean_pair (δ : ℝ) (g f : b.VelL) :
    ⟪c.mean δ g,f⟫ = ∫ u, ⟪c.evolve (δ*u) g,f⟫ ∂Stream.uniform := by
  have := c.probability
  have hg := Lp.coeFn_compMeasurePreserving g c.avg_start
  have hf := Lp.coeFn_compMeasurePreserving f (c.timed_map δ)
  have he : (fun x => ⟪lift c.avg_start g x,lift (c.timed_map δ) f x⟫) =ᵐ[b.AverageLaw c.positive]
      fun x => ⟪g x.2.1,f (c.read (δ*x.1) x.2)⟫ := by
    filter_upwards [hg,hf] with x hx hy
    exact congrArg₂ (inner ℝ) hx hy
  have hi := (L2.integrable_inner (𝕜 := ℝ) (lift c.avg_start g) (lift (c.timed_map δ) f)).congr he
  rw [Initial.mean,push,ContinuousLinearMap.adjoint_inner_left]
  change ⟪lift c.avg_start g,lift (c.timed_map δ) f⟫ = _
  rw [L2.inner_def,integral_congr_ae he,integral_prod _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  change _ = ⟪push (c.read_map (δ*u)) (lift (b.start_map c.positive) g),f⟫
  rw [push,ContinuousLinearMap.adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving g (b.start_map c.positive),
    Lp.coeFn_compMeasurePreserving f (c.read_map (δ*u))] with x hx hy
  exact congrArg₂ (inner ℝ) hx.symm hy.symm

end BPS.Blocks
