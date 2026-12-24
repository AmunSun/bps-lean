module

public import BPS.Measurable
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Integrability for every finite expansion by a homothety toward an interior ball. -/

public section
open Real Set MeasureTheory Filter Metric
open scoped Topology
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] (b : Blocks E D)

@[expose] noncomputable def base (x : E) := b.f (b.K x) + Moreau.quad b.α b.o x

theorem base_convex : ConvexOn ℝ univ b.base := by
  have hf : ConvexOn ℝ univ (fun x => b.f (b.K x)) := by
    simpa [Function.comp_def] using b.first.convex.comp_linearMap b.K.toLinearMap
  exact hf.add (Moreau.quadratic _ _ b.ha).convex

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [Measure.IsAddHaarMeasure m]

theorem inner_ball (hz : 0 < ∫ x, b.A x 0 ∂m) :
    ∃ (c : E) (r H : ℝ), 0 < r ∧ ∀ z, ‖z-c‖ ≤ r → z ∈ b.S ∧ b.h z ≤ H := by
  have hi : (interior b.S).Nonempty := by
    by_contra! hempty
    have hn : m b.S = 0 := measure_mono_null (show b.S ⊆ frontier b.S by
      rw [frontier,hempty,sdiff_empty]; exact subset_closure) (b.convex.1.addHaar_frontier m)
    apply hz.ne'
    apply integral_eq_zero_of_ae
    filter_upwards [show ∀ᵐ x ∂m, x ∉ b.S by simpa [ae_iff] using hn] with x hx
    simp [b.target,hx]
  obtain ⟨c,hc⟩ := hi
  have hct : ContinuousAt b.h c :=
    b.convex.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hc)
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (mem_interior_iff_mem_nhds.mp hc)
      (hct.eventually (gt_mem_nhds (show b.h c < b.h c+1 by linarith))))
  refine ⟨c,r,b.h c+1,hr,fun z hz' => ?_⟩
  have h := hb (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz'))
  exact ⟨h.1,le_of_lt h.2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pullback {c x z : E} {r H k M : ℝ}
    (hball : ∀ w, ‖w-c‖ ≤ r → w ∈ b.S ∧ b.h w ≤ H)
    (hmin : ∀ y ∈ b.S, M ≤ b.base y + b.h y)
    (hk : 0 < k) (hz : z ∈ b.S) (hd : ‖x-z‖ ≤ k*r) :
    b.raw x z ≤ exp (k*(b.base c+H-M))*b.A ((1+k)⁻¹ • (x + k • c)) 0 := by
  let a := (1+k)⁻¹
  let w := c + k⁻¹ • (x-z)
  let y := a • (x + k • c)
  have ha : 0 < a := by unfold a; positivity
  have hab : a + a*k = 1 := by unfold a; field_simp
  have hw := hball w (by
    unfold w
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk),
      inv_mul_le_iff₀ hk]
    exact hd)
  have ey : a • z + (a*k) • w = y := by
    unfold w y
    rw [smul_add (a*k), ← mul_smul, mul_assoc, mul_inv_cancel₀ hk.ne',mul_one]
    module
  have ey' : a • x + (a*k) • c = y := by unfold y; module
  have h1 := b.convex.2 hz hw.1 ha.le (mul_pos ha hk).le hab
  have h2 := b.base_convex.2 (mem_univ x) (mem_univ c) ha.le (mul_pos ha hk).le hab
  have hy := b.convex.1 hz hw.1 ha.le (mul_pos ha hk).le hab
  rw [ey] at h1 hy
  rw [ey'] at h2
  simp only [smul_eq_mul] at h1 h2
  change b.raw x z ≤ exp _ * b.A y 0
  rw [target,ite_eq_left hy,raw,raw,← exp_add,exp_le_exp]
  change -(b.base x + b.h z) ≤ k*(b.base c+H-M) + -(b.base y + b.h y)
  apply le_of_mul_le_mul_left _ ha
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hw.2 (mul_pos ha hk).le,
    mul_le_mul_of_nonneg_left (hmin y hy) (mul_pos ha hk).le,
    congrArg (fun t => t*(b.base y+b.h y)) hab]

theorem finite (he : b.ClosedEpi) (hz : 0 < ∫ x, b.A x 0 ∂m)
    {M : ℝ} (hmin : ∀ y ∈ b.S, M ≤ b.base y + b.h y)
    (t : ℝ) (ht : 0 ≤ t) : Integrable (fun x => b.A x t) m := by
  obtain ⟨c,r,H,hr,hball⟩ := b.inner_ball hz
  let k := (b.scale*t+1)/r
  have hs := b.scales.1
  have hk : 0 < k := by unfold k; positivity
  let F := fun x => b.A ((1+k)⁻¹ • (x + k • c)) 0
  have hi : Integrable F m := by
    apply Integrable.of_integral_ne_zero
    unfold F
    have h := integral_add_right_eq_self (μ := m) (fun x => b.A ((1+k)⁻¹ • x) 0) (k • c)
    rw [h,Measure.integral_comp_inv_smul_of_nonneg m (fun x => b.A x 0)
      (by positivity : 0 ≤ 1+k),smul_eq_mul]
    positivity
  have hm : Measurable (fun x => b.A x t) :=
    (b.measurable_slice he le_rfl).comp (measurable_id.prodMk measurable_const)
  apply (hi.const_mul (exp (k*(b.base c+H-M)))).mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (b.nonneg x t ht)]
  apply csSup_le (show (b.levels 0 x t).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro v (rfl|⟨z,hz',w,hw,hc,rfl⟩)
  · exact mul_nonneg (exp_pos _).le (b.nonneg _ _ le_rfl)
  rw [zero_mul,exp_zero,one_mul]
  apply b.pullback hball hmin hk hz'
  have heq : k*r = b.scale*t+1 := div_mul_cancel₀ _ hr.ne'
  rw [heq]
  exact (le_of_sq_le_sq (show ‖x-z‖^2 ≤ (b.scale*t)^2 by nlinarith) (by positivity)).trans
    (by linarith)

omit [Measure.IsAddHaarMeasure m] in
theorem ellipsoid_integral (he : b.ClosedEpi) {δ t : ℝ} (hd : 0 ≤ δ) (ht : 0 ≤ t)
    (hi : Integrable (fun x => b.A x t) m) :
    b.mass m 0 t ≤ b.mass m δ t ∧ b.mass m δ t ≤ exp (δ*b.scale*t)*b.mass m 0 t := by
  have hme : Measurable (fun x => b.slice δ x t) :=
    (b.measurable_slice he hd).comp (measurable_id.prodMk measurable_const)
  have hh := hi.const_mul (exp (δ*b.scale*t))
  have hδ : Integrable (fun x => b.slice δ x t) m := by
    apply hh.mono' hme.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg ((b.nonneg x t ht).trans (b.sandwich hd ht x).1)]
    exact (b.sandwich hd ht x).2
  refine ⟨integral_mono hi hδ (fun x => (b.sandwich hd ht x).1),?_⟩
  have h := integral_mono hδ hh (fun x => (b.sandwich hd ht x).2)
  rw [integral_const_mul] at h
  exact h

end BPS.Blocks
