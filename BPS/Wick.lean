module

public import BPS.SpeedMoments
public import BPS.GradientSpace

/-! Centered quadratic velocity observables and their exact covariance. -/

public section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace BPS.Velocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem fourth (u : E) : (∫ v, ⟪u,v⟫^4 ∂stdGaussian E) = 3 * ‖u‖^4 := by
  by_cases hu : u = 0
  · simp [hu]
  let w := ‖u‖⁻¹ • u
  have hn := norm_ne_zero_iff.mpr hu
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖u‖⁻¹ • u from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹),inv_mul_cancel₀ hn]
  have he (v) : ⟪u,v⟫^4 = ‖u‖^4 * ⟪w,v⟫^4 := by
    rw [← mul_pow,← real_inner_smul_left,show ‖u‖ • w = u from smul_inv_smul₀ hn _]
  simp_rw [he,integral_const_mul,velocity_fourth hw,mul_comm]

theorem fourth_int (u : E) : Integrable (fun v => ⟪u,v⟫^4) (stdGaussian E) := by
  by_cases hu : u = 0
  · simp [hu]
  exact Integrable.of_integral_ne_zero ((fourth u).trans_ne (by positivity))

theorem square_mem (u : E) : MemLp (fun v => ⟪u,v⟫^2) 2 (stdGaussian E) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  simp_rw [← pow_mul]
  exact fourth_int u

theorem mixed (u w : E) :
    (∫ v, ⟪u,v⟫^2 * ⟪w,v⟫^2 ∂stdGaussian E) =
      ‖u‖^2 * ‖w‖^2 + 2 * ⟪u,w⟫^2 := by
  have he (v) : ⟪u+w,v⟫^4 + ⟪u-w,v⟫^4 =
      (2*(⟪u,v⟫^4+⟪w,v⟫^4)) + 12*(⟪u,v⟫^2*⟪w,v⟫^2) := by
    rw [inner_add_left,inner_sub_left]
    ring
  have h := integral_congr_ae (ae_of_all (stdGaussian E) he)
  erw [integral_add (fourth_int _) (fourth_int _),fourth,fourth,
    integral_add (((fourth_int u).add (fourth_int w)).const_mul 2)
      (((square_mem u).integrable_mul (square_mem w)).const_mul 12),
    integral_const_mul,integral_const_mul,integral_add (fourth_int _) (fourth_int _),fourth,fourth] at h
  rw [show ‖u+w‖^4 = (‖u+w‖^2)^2 by ring,show ‖u-w‖^4 = (‖u-w‖^2)^2 by ring,
    norm_add_sq_real,norm_sub_sq_real] at h
  simp only [Pi.mul_apply] at h
  linarith only [h]


noncomputable abbrev L (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] := Flow.Space (stdGaussian E)

@[expose] noncomputable def raw (u : E) : L E := (square_mem u).toLp _

@[expose] noncomputable def center (u : E) : L E :=
  raw u - ‖u‖^2 • Lp.const 2 (stdGaussian E) (1:ℝ)

theorem raw_eq (u : E) : ⇑(raw u) =ᵐ[stdGaussian E] fun v => ⟪u,v⟫^2 :=
  (square_mem u).coeFn_toLp

theorem raw_inner (u w : E) :
    ⟪raw u,raw w⟫ = ‖u‖^2 * ‖w‖^2 + 2*⟪u,w⟫^2 := by
  rw [L2.inner_def,← mixed]
  apply integral_congr_ae
  filter_upwards [raw_eq u,raw_eq w] with v h h'
  rw [h,h',Real.inner_apply,mul_comm]

theorem centered_inner (u w : E) : ⟪center u,center w⟫ = 2 * ⟪u,w⟫^2 := by
  let o := Lp.const 2 (stdGaussian E) (1:ℝ)
  have ho : ⇑o =ᵐ[stdGaussian E] fun _ => 1 := Lp.coeFn_const _ _ _
  have hh (a : E) : ⟪raw a,o⟫ = ‖a‖^2 := by
    rw [L2.inner_def,← Blocks.velocity_square]
    apply integral_congr_ae
    filter_upwards [ho,raw_eq a] with v hv he
    rw [he,hv,Real.inner_apply,mul_one]
  have hc : ⟪o,o⟫ = 1 := by
    rw [L2.inner_def]
    exact integral_eq_const (ho.mono fun v hv => by simp [hv])
  change ⟪raw u - ‖u‖^2 • o,raw w - ‖w‖^2 • o⟫ = _
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    raw_inner,real_inner_comm (raw w) o,hh,hh,hc]
  ring

@[expose] noncomputable def quad (u w : E) : L E :=
  (4:ℝ)⁻¹ • (center (u+w) - center (u-w))

theorem quad_inner (u w x y : E) :
    ⟪quad u w,quad x y⟫ = ⟪u,x⟫*⟪w,y⟫ + ⟪u,y⟫*⟪w,x⟫ := by
  simp only [quad,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
    centered_inner,inner_add_left,inner_add_right]
  ring


theorem center_eq (u : E) :
    ⇑(center u) =ᵐ[stdGaussian E] fun v => ⟪u,v⟫^2 - ‖u‖^2 := by
  let o := Lp.const 2 (stdGaussian E) (1:ℝ)
  have ho : ⇑o =ᵐ[stdGaussian E] fun _ => 1 := Lp.coeFn_const _ _ _
  filter_upwards [Lp.coeFn_sub (raw u) (‖u‖^2 • o),Lp.coeFn_smul (‖u‖^2) o,ho,raw_eq u]
    with v hh hs hv hr
  change (raw u - ‖u‖^2 • o) v = _
  simp only [hh,Pi.sub_apply,hr,hs,Pi.smul_apply,hv,smul_eq_mul,mul_one]

theorem quad_eq (u w : E) :
    ⇑(quad u w) =ᵐ[stdGaussian E] fun v => ⟪u,v⟫ * ⟪w,v⟫ - ⟪u,w⟫ := by
  filter_upwards [Lp.coeFn_smul (4:ℝ)⁻¹ (center (u+w)-center (u-w)),
    Lp.coeFn_sub (center (u+w)) (center (u-w)),center_eq (u+w),center_eq (u-w)]
    with v hs hd hp hm
  simp only [quad,hs,Pi.smul_apply,smul_eq_mul,hd,Pi.sub_apply,hp,hm,
    inner_add_left,inner_sub_left,norm_add_sq_real,norm_sub_sq_real]
  ring

variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) (H : ι → ι → ℝ)

@[expose] noncomputable def quadratic : L E :=
  ∑ i, ∑ j, H i j • quad (e i) (e j)

theorem coefficient (i j : ι) :
    ⟪quad (e i) (e j),quadratic e H⟫ = H i j + H j i := by
  classical
  simp only [quadratic,inner_sum,real_inner_smul_right,quad_inner,
    orthonormal_iff_ite.mp e.orthonormal,mul_add,Finset.sum_add_distrib]
  simp [mul_ite]

theorem quadratic_norm (hs : ∀ i j, H i j = H j i) :
    ‖quadratic e H‖^2 = 2 * ∑ i, ∑ j, H i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; unfold quadratic
  simp only [sum_inner,real_inner_smul_left,coefficient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring


theorem quadratic_eq :
    ⇑(quadratic e H) =ᵐ[stdGaussian E] fun v =>
      (∑ i, ∑ j, H i j * (⟪e i,v⟫ * ⟪e j,v⟫)) - ∑ i, H i i := by
  classical
  let F := fun i j => H i j • quad (e i) (e j)
  have hh (i j) : ⇑(F i j) =ᵐ[stdGaussian E] fun v =>
      H i j * (⟪e i,v⟫ * ⟪e j,v⟫ - ⟪e i,e j⟫) :=
    (Lp.coeFn_smul _ _).trans ((quad_eq (e i) (e j)).const_smul _)
  have hr (i) := (Lp.coeFn_finsetSum Finset.univ (F i)).trans
    (eventuallyEq_sum fun j _ => hh i j)
  have hk := (Lp.coeFn_finsetSum Finset.univ (fun i => ∑ j, F i j)).trans
    (eventuallyEq_sum fun i _ => hr i)
  refine hk.trans (Filter.Eventually.of_forall fun v => ?_)
  simp [Finset.sum_apply,mul_sub,Finset.sum_sub_distrib,orthonormal_iff_ite.mp e.orthonormal,
    mul_ite]

theorem quadratic_variance (hs : ∀ i j, H i j = H j i) :
    (∫ v, ((∑ i, ∑ j, H i j * (⟪e i,v⟫ * ⟪e j,v⟫)) - ∑ i, H i i)^2 ∂stdGaussian E) =
      2 * ∑ i, ∑ j, H i j ^ 2 := by
  rw [← quadratic_norm e H hs,Flow.square]
  exact integral_congr_ae ((quadratic_eq e H).symm.mono fun _ h => congrArg (· ^ 2) h)

end BPS.Velocity
