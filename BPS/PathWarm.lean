module

public import BPS.PathGeometry

/-! Appendix G, step 3. A midpoint Prékopa–Leindler comparison gives the same e^4 warm bound directly, without a quantile map. -/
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

omit [CompleteSpace D] in
theorem Path.product_bound (p : Path b u v) :
    (∫ x, tilt b 1 x) * (∫ x, tilt b (-1) x) ≤ exp 4 * (∫ x, tilt b 0 x)^2 := by
  let h := fun x => exp 2 * tilt b 0 x
  have hn (r x) : 0 ≤ tilt b r x := indicator_nonneg (fun _ _ => (exp_pos _).le) x
  have hz := p.tilt_finite 0
  have h₁ := p.tilt_finite 1
  have h₂ := p.tilt_finite (-1)
  have hh : 0 < ∫ x, h x := by
    unfold h
    rw [integral_const_mul]
    exact mul_pos (exp_pos _) hz.2
  have hc := PL.integral (μ := volume) _ _ h (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num) h₁.1 h₂.1
    (hz.1.const_mul (exp 2)) (hn 1) (hn (-1)) (fun x => mul_nonneg (exp_pos _).le (hn 0 x))
    h₁.2 h₂.2 hh

  have ha : ∀ r x, 0 < tilt b r x → x ∈ b.S := by
    intro r x hx
    by_contra he
    simp [tilt,he] at hx
  have he := hc (by
    intro x y hx hy
    have hx' := ha _ _ hx
    have hy' := ha _ _ hy
    have hm := b.convex.1 hx' hy' (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    unfold h tilt
    rw [indicator_of_mem hx',indicator_of_mem hy',indicator_of_mem hm,log_exp,log_exp,
      ← exp_add,exp_le_exp]
    have he : (1/2:ℝ) • x + (1/2:ℝ) • y - b.o = (1/2:ℝ) • ((x-b.o)+(y-b.o)) := by module
    have hxy : x-y = (x-b.o)-(y-b.o) := by abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have hd : ‖(x-b.o)+(y-b.o)‖^2 + ‖x-y‖^2 = 2*‖x-b.o‖^2 + 2*‖y-b.o‖^2 := by
      rw [hxy,norm_add_sq_real,norm_sub_sq_real (x-b.o) (y-b.o)]
      ring
    linarith only [hd,p.lipschitz x y,sq_nonneg (‖x-y‖-4)])
  unfold h at he
  rw [integral_const_mul,log_mul (exp_pos _).ne' hz.2.ne',log_exp] at he
  rw [← log_le_log_iff (mul_pos h₁.2 h₂.2)
    (mul_pos (exp_pos _) (pow_pos hz.2 _)),log_mul h₁.2.ne' h₂.2.ne',
    log_mul (exp_pos _).ne' (pow_pos hz.2 _).ne',log_exp,log_pow]
  norm_num
  linarith


omit [CompleteSpace D] in
theorem Path.warm (p : Path b u v) :
    let μ := law volume (fun x => b.A x 0)
    let ν := law volume (tilt b 0)
    IsProbabilityMeasure ν ∧ ν ≪ μ ∧
    Integrable (fun x => (ν.rnDeriv μ x).toReal) ν ∧
    (∫ x, (ν.rnDeriv μ x).toReal ∂ν) - 1 ≤ exp 4-1 := by
  rw [p.target_eq]
  let μ := law volume (tilt b (-1))
  let ν := law volume (tilt b 0)
  let Z := fun r => ∫ x, tilt b r x
  have hz (r) : 0 < Z r := (p.tilt_finite r).2
  have hn (r x) : 0 ≤ tilt b r x := indicator_nonneg (fun _ _ => (exp_pos _).le) x
  have hf : Continuous b.f := by rw [funext p.tv]; fun_prop
  have hm (r) : Measurable (tilt b r) :=
    Measurable.indicator (by fun_prop) p.closed.measurableSet
  have hp (r) : IsProbabilityMeasure (law volume (tilt b r)) :=
    probability (p.tilt_finite r).1 (hn r) (hz r)
  have : IsProbabilityMeasure μ := hp (-1)
  let R := fun x => exp (b.f (b.K x)) * (Z (-1)/Z 0)
  have hR : Measurable R := by apply Continuous.measurable; unfold R; fun_prop
  have hr (x) : 0 ≤ R x := mul_nonneg (exp_pos _).le (div_nonneg (hz _).le (hz _).le)
  have hchange : μ.withDensity (fun x => ENNReal.ofReal (R x)) = ν := by
    unfold μ ν law
    rw [← withDensity_mul _ ((hm _).div_const _).ennreal_ofReal hR.ennreal_ofReal]
    congr 1
    funext x
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (div_nonneg (hn _ _) (hz _).le)]
    congr 1
    change tilt b (-1) x / Z (-1) * R x = tilt b 0 x / Z 0
    by_cases hx : x ∈ b.S
    · have hc : tilt b (-1) x * exp (b.f (b.K x)) = tilt b 0 x := by
        rw [tilt,tilt,indicator_of_mem hx,indicator_of_mem hx,← exp_add]
        congr 1
        ring
      unfold R
      rw [← hc]
      have h₁ := hz (-1)
      have h₂ := hz 0
      field_simp
    simp [tilt,hx]

  have hac : ν ≪ μ := hchange ▸ withDensity_absolutelyContinuous _ _
  have hder := Measure.rnDeriv_withDensity μ hR.ennreal_ofReal
  rw [hchange] at hder
  have he : (fun x => (ν.rnDeriv μ x).toReal) =ᵐ[ν] R := by
    filter_upwards [hac.ae_le hder] with x hx
    exact (congrArg ENNReal.toReal hx).trans (ENNReal.toReal_ofReal (hr x))
  have hprod : (fun x => tilt b 0 x * R x) = fun x => tilt b 1 x * (Z (-1)/Z 0) := by
    funext x
    unfold R
    rw [← mul_assoc]
    by_cases hx : x ∈ b.S
    · rw [tilt,tilt,indicator_of_mem hx,indicator_of_mem hx,← exp_add]
      congr 2
      ring
    simp [tilt,hx]
  have hi : Integrable R ν := by
    rw [show ν = law volume (tilt b 0) from rfl,law,
      integrable_withDensity_iff_integrable_smul' ((hm _).div_const _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (div_nonneg (hn 0 _) (p.tilt_finite 0).2.le),smul_eq_mul,div_mul_eq_mul_div]
    have hj : Integrable (fun x => tilt b 0 x * R x) := by
      rw [hprod]
      exact (p.tilt_finite 1).1.mul_const _
    exact hj.div_const _
  refine ⟨hp 0,hac,hi.congr he.symm,sub_le_sub (b := exp 4) ?_ le_rfl⟩
  rw [integral_congr_ae he]
  have he' := weighted_event (hm 0) (hn _) (hz _) MeasurableSet.univ R
  rw [setIntegral_univ,setIntegral_univ,hprod] at he'
  conv_rhs at he' => lhs; rw [integral_mul_const]
  unfold ν
  rw [he']
  change Z 1 * (Z (-1)/Z 0) / Z 0 ≤ _
  rw [div_le_iff₀ (hz 0),← mul_div_assoc,div_le_iff₀ (hz 0),mul_assoc,← sq]
  exact p.product_bound

end BPS.Denoise
