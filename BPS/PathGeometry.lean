module

public import BPS.CrossClock
import all BPS.Measurable
import all BPS.Growth
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Corollary 5.2. A ball inside the orthant controls the mass at P = 3d. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Denoise
open Blocks Weighted Moreau
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D}
    {n : ℕ} {u : OrthonormalBasis (Fin (n+1)) ℝ E}
    {v : OrthonormalBasis (Fin n) ℝ D}

omit [CompleteSpace D] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Path.closed (p : Path b u v) : IsClosed b.S := by
  rw [show b.S = ⋂ i, {x | 0 ≤ ⟪u i,x⟫} by ext x; simp [p.orthant]]
  exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

omit [CompleteSpace D] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Path.ball (p : Path b u v) :
    ∃ c : E, (∀ x, ‖x-c‖ ≤ 1 → x ∈ b.S) ∧ b.base c ≤ ((n+1:ℕ):ℝ)/2 := by
  let c := ∑ i, u i
  have hc (i) : ⟪u i,c⟫ = 1 := by
    unfold c
    rw [inner_sum,Finset.sum_eq_single i]
    · simp [u.orthonormal.norm_eq_one]
    · exact fun j _ hj => u.orthonormal.2 (Ne.symm hj)
    simp
  refine ⟨c,?_,?_⟩
  · intro x hx
    rw [p.orthant]
    intro i
    have h := real_inner_le_norm (u i) (c-x)
    rw [inner_sub_right,hc,u.orthonormal.norm_eq_one,norm_sub_rev] at h
    linarith

  have hn : ‖c-b.o‖^2 ≤ ((n+1:ℕ):ℝ) := by
    rw [← u.sum_sq_norm_inner_right]
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans_eq (by simp)
    intro i _
    rw [inner_sub_right,hc,Real.norm_eq_abs,sq_abs]
    nlinarith [(p.signal i).1,(p.signal i).2]
  simpa [Blocks.base,p.tv,p.diff,hc,quad,p.alpha] using
    (div_le_div_of_nonneg_right hn (by norm_num : (0:ℝ) ≤ 2))

noncomputable def tilt (b : Blocks E D) (r : ℝ) :=
  b.S.indicator fun x => exp (r*b.f (b.K x) - ‖x-b.o‖^2/2)

omit [CompleteSpace D] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Path.target_eq (p : Path b u v) : (fun x => b.A x 0) = tilt b (-1) := by
  funext x
  by_cases hx : x ∈ b.S
  · simp [b.target,hx,raw,p.zero x hx,quad,p.alpha,tilt,sub_eq_add_neg,add_comm]
  simp [b.target,hx,tilt]

omit [CompleteSpace D] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Path.lipschitz (p : Path b u v) (x y : E) :
    b.f (b.K x) - b.f (b.K y) ≤ 2*‖x-y‖ := by
  have h := b.lip (b.K x) (b.K y)
  rw [p.L,one_mul,← map_sub] at h
  exact h.trans ((b.K.le_opNorm _).trans (mul_le_mul_of_nonneg_right p.norm (norm_nonneg _)))

omit [CompleteSpace D] in
theorem Path.tilt_finite (p : Path b u v) (r : ℝ) :
    Integrable (tilt b r) ∧ 0 < ∫ x, tilt b r x := by
  have hg : Integrable (fun x : E => exp (-(1/4:ℝ) * ‖x‖^2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := ((1/4:ℝ):ℂ)) (by norm_num) 0 (0:E)).norm
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h
  have hf : Continuous b.f := by rw [funext p.tv]; fun_prop
  have hi : Integrable (tilt b r) := by
    apply Integrable.indicator _ p.closed.measurableSet
    apply ((hg.comp_sub_right b.o).const_mul (exp (r*b.f (b.K b.o)+4*r^2))).mono' (by fun_prop)
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add,exp_le_exp]
    have h := p.lipschitz b.o x
    rw [norm_sub_rev] at h
    rcases le_total 0 r with hr|hr
    · linarith only [mul_le_mul_of_nonneg_left (p.lipschitz x b.o) hr,
        sq_nonneg (‖x-b.o‖-4*r)]
    linarith only [mul_le_mul_of_nonpos_left h hr,sq_nonneg (‖x-b.o‖+4*r)]
  refine ⟨hi,(integral_pos_iff_support_of_nonneg
    (fun x => indicator_nonneg (fun _ _ => (exp_pos _).le) x) hi).mpr ?_⟩
  obtain ⟨c,hc,_⟩ := p.ball
  refine (Metric.measure_ball_pos volume c (by norm_num : (0:ℝ) < 1)).trans_le
    (measure_mono ?_)
  intro x hx
  rw [Metric.mem_ball,dist_eq_norm] at hx
  change tilt b r x ≠ 0
  rw [tilt,indicator_of_mem (hc x hx.le)]
  exact (exp_pos _).ne'


omit [CompleteSpace D] in
theorem Path.mass (p : Path b u v) : b.MassInput := by
  have hl (x) (hx : x ∈ b.S) : 0 ≤ b.base x + b.h x := by
    rw [p.zero _ hx,Blocks.base,p.tv,quad,p.alpha]
    positivity
  have he : b.ClosedEpi := by
    have h : {z : E × ℝ | z.1 ∈ b.S ∧ b.h z.1 ≤ z.2} =
        Prod.fst ⁻¹' b.S ∩ {z | 0 ≤ z.2} := by
      ext z
      simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage]
      by_cases hz : z.1 ∈ b.S
      · simp [hz,p.zero _ hz]
      simp [hz]
    unfold ClosedEpi
    rw [h]
    exact (p.closed.preimage continuous_fst).inter (isClosed_le continuous_const continuous_snd)
  have hz : 0 < ∫ x, b.A x 0 := by rw [p.target_eq]; exact (p.tilt_finite _).2
  obtain ⟨c,hc,hb⟩ := p.ball
  refine Or.inr ⟨he,hz,⟨0,hl⟩,Or.inr ?_⟩
  unfold BallBound
  refine ⟨c,1,0,0,one_pos,fun x hx => ⟨hc x hx,(p.zero x (hc x hx)).le⟩,hl,?_⟩
  rw [p.perimeter,Module.finrank_eq_card_basis u.toBasis,Fintype.card_fin]
  linarith [p.dimension]

end BPS.Denoise
