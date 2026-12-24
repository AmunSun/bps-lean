module

public import BPS.PhaseCoreWeight
public import BPS.BounceLimit

/-! Localization of the two adjoint graph identities. Both refreshment
and reflection act as bounded operators after a compact multiplier. -/

public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

open Flow Weighted ContinuousLinearMap

theorem turn_free : MeasurePreserving b.turn (freeLaw E) (freeLaw E) := by
  have h := MeasurePreserving.id (volume : Measure E)
  exact h.skew_product (g := fun x => mirror (b.G x)) b.turn_meas.snd
    (ae_of_all _ fun x => stdGaussian_map (mirror (b.G x)))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem flight_prod {φ ψ : Phase E → ℝ} (hf : ContDiff ℝ 1 φ) (hg : ContDiff ℝ 1 ψ)
    (z : Phase E) : flightD (φ*ψ) z = flightD φ z * ψ z + φ z * flightD ψ z := by
  have hu := (hf.differentiable one_ne_zero z).hasFDerivAt
  have hv := (hg.differentiable one_ne_zero z).hasFDerivAt
  unfold flightD
  rw [(hu.mul hv).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

variable {b} (hz : 0 < ∫ x, b.U x) [IsProbabilityMeasure (law volume b.U)]
include hz

theorem free_to_phase (γ : ℝ) {w : Phase E → ℝ} (hw : ContDiff ℝ 1 w)
    (hk : HasCompactSupport w) (ht : ∀ z, w (b.turn z) = w z) :
    ∃ B J : FreeL E →L[ℝ] b.VelL,
      (∀ y : b.VelL, ⇑(adjoint B y) =ᵐ[freeLaw E] fun z => b.phaseWeight z * w z * y z) ∧
      ∀ g h, FreeTest ∞ g h → b.PhaseTest γ (B g) (B h + J g) := by
  obtain ⟨B,hB,hB'⟩ := cross_exists hz hw.continuous hk
  obtain ⟨C,hC,_⟩ := cross_exists hz (flightD_cont hw) (flightD_support hk)
  obtain ⟨R,hR,_⟩ := cross_exists hz (b.rate_cont.mul hw.continuous) hk.mul_left
  let T := (lift b.turn_free).toContinuousLinearMap
  let J := C + γ • (b.phasePi.comp B - B) + R.comp (T - ContinuousLinearMap.id ℝ _)
  refine ⟨B,J,hB',?_⟩
  rintro g h ⟨φ,hf,hl,hg,hh⟩
  have he : ⇑(B g) =ᵐ[b.phaseLaw] w * φ := (phase_ae hz).mpr <|
    (hB g).trans (hg.mono fun z h => by simp [h])
  refine ⟨w*φ,hw.mul (hf.of_le (by simp)),hk.mul_right,he,?_⟩
  have hT : ⇑(T g) =ᵐ[freeLaw E] φ ∘ b.turn :=
    (Lp.coeFn_compMeasurePreserving g b.turn_free).trans (b.turn_free.quasiMeasurePreserving.ae hg)
  change ⇑(B h + (C g + γ • (b.phasePi (B g)-B g) + R (T g-g))) =ᵐ[b.phaseLaw] _
  let q := γ • (b.phasePi (B g)-B g)
  let r := R (T g-g)
  apply (phase_ae hz).mpr
  filter_upwards [(phase_ae hz).mp (Lp.coeFn_add (B h) (C g + q + r)),
    (phase_ae hz).mp (Lp.coeFn_add (C g + q) r),(phase_ae hz).mp (Lp.coeFn_add (C g) q),
    (phase_ae hz).mp (Lp.coeFn_smul γ (b.phasePi (B g)-B g)),
    (phase_ae hz).mp (Lp.coeFn_sub (b.phasePi (B g)) (B g)),
    (phase_ae hz).mp (b.phasePi_ae he), (phase_ae hz).mp he,
    hB h,hC g,hR (T g-g),Lp.coeFn_sub (T g) g,hT,hg,hh] with
    z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  change (B h + (C g+q+r)) z = b.generator γ (w*φ) z
  rw [h1,Pi.add_apply,h2,Pi.add_apply,h3,Pi.add_apply]
  unfold q r
  rw [h4,Pi.smul_apply,h5,Pi.sub_apply,h6,h7,h8,h9,h10,h11,Pi.sub_apply,h12,h13,h14,
    generator,flight_prod hw (hf.of_le (by simp)),reflectionTerm]
  simp only [smul_eq_mul,Pi.mul_apply,ht,Function.comp_apply]
  ring

theorem phase_to_free (γ : ℝ) (n : ℕ) :
    ∃ A : FreeL E →L[ℝ] b.VelL, ∃ J : b.VelL →L[ℝ] FreeL E,
      (∀ x : FreeL E, ⇑(A x) =ᵐ[freeLaw E] fun z => phaseCut n z * x z) ∧
      ∀ g h, b.PhaseTest γ g h → FreeTest 1 (adjoint A g) (adjoint A h - J g) := by
  let w := phaseCut (E := E) n
  let q := b.phaseWeight * w
  have hw := (phaseCut_smooth (E := E) n).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hk := phaseCut_compact (E := E) n
  have hq : ContDiff ℝ 1 q := b.phaseWeight_c1.mul hw
  have hc : Continuous (fun z => flightD q z / b.phaseWeight z) :=
    (flightD_cont hq).div b.phaseWeight_c1.continuous (fun z => (weight_pos hz z).ne')
  have hkc : HasCompactSupport (fun z => flightD q z / b.phaseWeight z) := by
    simp_rw [div_eq_mul_inv]
    exact (flightD_support (show HasCompactSupport q from hk.mul_left)).mul_right
  obtain ⟨A,hA,hA'⟩ := cross_exists hz hw.continuous hk
  obtain ⟨C,_,hC⟩ := cross_exists hz hc hkc
  obtain ⟨R,_,hR⟩ := cross_exists hz (b.rate_cont.mul hw.continuous) hk.mul_left
  let T := (lift b.turn_preserving).toContinuousLinearMap
  let J := γ • (adjoint A).comp (b.phasePi - ContinuousLinearMap.id ℝ _) +
    (adjoint R).comp (T - ContinuousLinearMap.id ℝ _) - adjoint C
  refine ⟨A,J,hA,?_⟩
  rintro g h ⟨φ,hf,hl,hg,hh⟩
  refine ⟨q*φ,hq.mul hf,hl.mul_left,?_,?_⟩
  · exact (hA' g).trans (((phase_ae hz).mp hg).mono fun z e => by simp [q,w,e])
  have hT : ⇑(T g) =ᵐ[b.phaseLaw] φ ∘ b.turn :=
    (Lp.coeFn_compMeasurePreserving g b.turn_preserving).trans (b.turn_preserving.quasiMeasurePreserving.ae hg)
  let p := γ • adjoint A (b.phasePi g - g)
  let r := adjoint R (T g - g)
  change ⇑(adjoint A h - (p+r-adjoint C g)) =ᵐ[freeLaw E] _
  filter_upwards [Lp.coeFn_sub (adjoint A h) (p+r-adjoint C g),
    Lp.coeFn_sub (p+r) (adjoint C g),Lp.coeFn_add p r,
    Lp.coeFn_smul γ (adjoint A (b.phasePi g - g)),
    hA' h,hA' (b.phasePi g - g),hR (T g-g),hC g,
    (phase_ae hz).mp (Lp.coeFn_sub (b.phasePi g) g),
    (phase_ae hz).mp (Lp.coeFn_sub (T g) g),(phase_ae hz).mp (b.phasePi_ae hg),
    (phase_ae hz).mp hT,(phase_ae hz).mp hg,(phase_ae hz).mp hh] with
    z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  rw [h1,Pi.sub_apply,h2,Pi.sub_apply,h3,Pi.add_apply]
  unfold p r
  rw [h4,Pi.smul_apply,h5,h6,h7,h8,h9,Pi.sub_apply,h10,Pi.sub_apply,h11,h12,h13,h14,
    generator,reflectionTerm,flight_prod hq hf,mul_div_cancel₀ _ (weight_pos hz z).ne']
  simp only [q,w,smul_eq_mul,Pi.mul_apply,Function.comp_apply]
  ring

end BPS.Blocks
