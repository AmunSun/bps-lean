module

public import BPS.EnergyLimit
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Pass the concrete phase energy and its derivative through graph convergence. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Flow Weighted Parity Filter
open scoped Topology

variable [IsProbabilityMeasure (law volume b.U)]

attribute [local fun_prop] ContDiff.inner

omit [CompleteSpace D] in
theorem energy_smooth (a d : ℝ) : ContDiff ℝ 1 (b.energyAt a d) := by
  unfold energyAt Parity.energy
  dsimp only
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

@[expose] noncomputable def direction (a d : ℝ) (g v : b.VelL) :=
  fderiv ℝ (b.energyAt a d) g v

omit [CompleteSpace D] in
theorem direction_cont (a d : ℝ) :
    Continuous (Function.uncurry (b.direction a d)) := by
  have hc := (b.energy_smooth a d).continuous_fderiv (by norm_num)
  exact (hc.comp continuous_fst).clm_apply continuous_snd

omit [CompleteSpace D] in
theorem dir_deriv (a d : ℝ) {y : ℝ → b.VelL} {v : b.VelL} {t : ℝ}
    (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => b.energyAt a d (y s)) (b.direction a d (y t) v) t :=
  ((b.energy_smooth a d).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hy

@[expose] noncomputable def coreState (a : ℝ) (g tr B C : b.VelL) : State b.VelL :=
  let f := push b.position_map g
  let r := lift b.velocity_map g
  let o := (2:ℝ)⁻¹ • (g-r)
  ⟨⟨‖f‖,(2:ℝ)⁻¹ • (g+r) - lift b.position_map f,o,b.poisson a f⟩,
    tr,b.gradProj o,B,C⟩

theorem core_bounds {a d : ℝ} (ha : 0 < a) (hpi : b.Poincare volume a)
    (hz : 0 < ∫ x, b.U x) {g tr B C : b.VelL}
    (ht : ‖tr‖ ≤ transport d * ‖push b.position_map g‖)
    (hc : ‖C‖ ≤ bounce d * ‖push b.position_map g‖) :
    Bounds (b.coreState a g tr B C) (transport d) (bounce d) :=
  ⟨b.poisson_gap ha hpi hz _,ht,b.gradProj_bound _,hc⟩


@[expose] noncomputable def normForm (g : b.VelL) :=
  let f := push b.position_map g
  let r := lift b.velocity_map g
  (‖f‖^2 + ‖(2:ℝ)⁻¹ • (g+r) - lift b.position_map f‖^2 + ‖(2:ℝ)⁻¹ • (g-r)‖^2)/2

@[expose] noncomputable def mixForm (a : ℝ) (g : b.VelL) :=
  ⟪b.poisson a (push b.position_map g),(2:ℝ)⁻¹ • (g - lift b.velocity_map g)⟫

@[expose] noncomputable def gradForm (a : ℝ) (g : b.VelL) :=
  ‖b.poisson a (push b.position_map g)‖^2/2

omit [CompleteSpace D] in
theorem split_direction (a d : ℝ) (g v : b.VelL) :
    b.direction a d g v = fderiv ℝ b.normForm g v +
      2*Parity.rate d * fderiv ℝ (b.mixForm a) g v +
      2*Parity.rate d^2 * fderiv ℝ (b.gradForm a) g v := by
  have hn : ContDiff ℝ 1 b.normForm := by
    unfold normForm
    dsimp only
    simp only [← real_inner_self_eq_norm_sq]
    fun_prop
  have hm : ContDiff ℝ 1 (b.mixForm a) := by unfold mixForm; fun_prop
  have hw : ContDiff ℝ 1 (b.gradForm a) := by
    unfold gradForm
    simp only [← real_inner_self_eq_norm_sq]
    fun_prop
  let r := Parity.rate d
  have he : b.energyAt a d = b.normForm + (2*r) • b.mixForm a + (2*r^2) • b.gradForm a := by
    funext x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,energyAt,energy,normForm,mixForm,gradForm,r]
    ring

  have hd := (((hn.differentiable one_ne_zero g).hasFDerivAt.add
    ((hm.differentiable one_ne_zero g).hasFDerivAt.const_smul (2*r))).add
      ((hw.differentiable one_ne_zero g).hasFDerivAt.const_smul (2*r^2))).fderiv
  rw [direction,he,hd]
  rfl

/-- A graph approximation with the three form identities, constructed in RealizedPairs. -/
structure CorePairs (b : Blocks E D) [IsProbabilityMeasure (law volume b.U)]
    (a d : ℝ) (x v : b.VelL) where
  g : ℕ → b.VelL
  G : ℕ → b.VelL
  tr : ℕ → b.VelL
  B : ℕ → b.VelL
  C : ℕ → b.VelL
  transport_est : ∀ i, ‖tr i‖ ≤ transport d * ‖push b.position_map (g i)‖
  test_est : ∀ i, ‖C i‖ ≤ bounce d * ‖push b.position_map (g i)‖
  forms : ∀ i, Forms (b.coreState a (g i) (tr i) (B i) (C i))
    (transport d + Parity.rate d) (fderiv ℝ b.normForm (g i) (G i))
    (fderiv ℝ (b.mixForm a) (g i) (G i)) (fderiv ℝ (b.gradForm a) (g i) (G i))
  value : Tendsto g atTop (𝓝 x)
  generator : Tendsto G atTop (𝓝 v)

theorem graph_limit {a d : ℝ} (ha : 0 < a) (hpi : b.Poincare volume a)
    (hz : 0 < ∫ x, b.U x) {x v : b.VelL} (p : b.CorePairs a d x v) :
    Nonempty (Graph b.VelL d (b.energyAt a d x) (b.direction a d x v)) := by
  refine ⟨⟨fun i => b.coreState a (p.g i) (p.tr i) (p.B i) (p.C i),
    (fun i => fderiv ℝ b.normForm (p.g i) (p.G i)),
    (fun i => fderiv ℝ (b.mixForm a) (p.g i) (p.G i)),
    (fun i => fderiv ℝ (b.gradForm a) (p.g i) (p.G i)),fun i => b.core_bounds ha hpi hz (p.transport_est i) (p.test_est i),
    p.forms,((b.energy_cont a d).tendsto x).comp p.value,?_⟩⟩
  simp_rw [← b.split_direction a d]
  exact ((b.direction_cont a d).tendsto (x,v)).comp (p.value.prodMk_nhds p.generator)

variable {b} {ρ : Measure E} [IsProbabilityMeasure ρ] (c : b.Initial ρ γ)

@[expose] noncomputable def Initial.averaged (c : b.Initial ρ γ) (a δ t : ℝ) :=
  c.evolve (t/√a) (c.mean δ (lift b.position_map c.base))

/-- Intermediate graph condition. Semigroup.lean proves differentiability
in phase L² and reduces this condition to pairs for the explicit derivative.
The second-order bounds and generator identities are required on those pairs. -/
@[expose] def Initial.core (c : b.Initial ρ γ) (a d : ℝ) : Prop :=
  let _ := c.probability
  ∀ δ : ℝ, 0 < δ → ∀ t : ℝ, 0 < t →
    ∃ v : b.VelL, HasDerivAt (c.averaged a δ) v t ∧
      Nonempty (b.CorePairs a d (c.averaged a δ t) v)

omit [IsProbabilityMeasure (law volume b.U)] in
theorem Initial.domain_of_core {a d M ε : ℝ} (ha : 0 < a) (hpi : b.Poincare volume a)
    (h : c.core a d) : c.domain d a M ε := by
  have := c.probability
  apply c.domain_of_averages
  intro δ hδ t ht
  obtain ⟨v,hv,⟨p⟩⟩ := h δ hδ t ht
  exact ⟨_,b.dir_deriv a d hv,b.graph_limit ha hpi c.mass p⟩

end BPS.Blocks
