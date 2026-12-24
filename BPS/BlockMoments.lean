module

public import BPS.Minimum
public import BPS.Transition

/-! Removing the endpoint regularity assumptions from the block application. -/

public section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
open BPS.Weighted
namespace BPS
namespace Moments

theorem energy_integrable {X : Type*} [MeasurableSpace X] {ρ μ : Measure X}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] {W : X → ℝ}
    (hw : Measurable W) (hn : ∀ x, 0 ≤ W x)
    (hg : Integrable (fun x => exp (W x / 2)) μ)
    (ha : ρ ≪ μ) (hi : Integrable (fun x => (ρ.rnDeriv μ x).toReal) ρ) :
    Integrable W ρ := by
  let r := fun x => (ρ.rnDeriv μ x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hs := (integrable_toReal_rnDeriv_mul_iff ha).mpr hi
  apply (integrable_toReal_rnDeriv_mul_iff ha).mp
  apply (hs.add (hg.const_mul 4)).mono' (hr.mul hw).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖r x * W x‖ ≤ r x*r x + 4*exp (W x/2)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hn x))]
  have hh := pow_le_pow_left₀ (show 0 ≤ W x/4 from by have := hn x; positivity)
    (show W x/4 ≤ exp (W x/4) by linarith [add_one_le_exp (W x/4)]) 2
  rw [sq (exp _),← exp_add,show W x/4 + W x/4 = W x/2 by ring] at hh
  linarith only [hh,sq_nonneg (r x-W x/2)]

end Moments

namespace Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ E]
  [CompleteSpace D] [MeasurableSpace E] [BorelSpace E]
  (b : Blocks E D) {m : Measure E} [Measure.IsAddHaarMeasure m]

@[expose] noncomputable def W (x : E) := b.V x - sInf (range b.V)
@[expose] noncomputable def signed (z : E × E) := ⟪z.2,b.G z.1⟫

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_G : Continuous b.G := by
  apply LipschitzWith.continuous (K := ⟨b.β,b.beta_pos.le⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact b.smooth.2 x y

theorem center (hi : Integrable b.U m) :
    (∃ x, b.W x = 0) ∧ (∀ x, 0 ≤ b.W x) ∧
    (∀ x, b.U x = exp (-sInf (range b.V))*exp (-b.W x)) := by
  obtain ⟨x,hx⟩ := b.minimum hi
  have h : IsLeast (range b.V) (b.V x) := ⟨mem_range_self _,by
    rintro _ ⟨y,rfl⟩
    exact hx y⟩
  simp only [W,h.csInf_eq,U,← exp_add]
  refine ⟨⟨x,sub_self _⟩,fun y => sub_nonneg.mpr (hx y),fun y => ?_⟩
  congr 1
  ring

theorem slope_integrable {ν : Measure (E × E)}
    (hn : ∀ x, 0 ≤ b.W x) (hi : Integrable b.W (ν.map Prod.fst))
    (hv : Integrable (fun z => ‖z.2‖^2) ν) :
    Integrable b.signed ν := by
  have hw : Continuous b.W :=
    (continuous_iff_continuousAt.mpr (fun x => (b.smooth.1 x).continuousAt)).sub continuous_const
  have h1 := (integrable_map_measure hw.measurable.aestronglyMeasurable
    measurable_fst.aemeasurable).mp hi
  have hc : Continuous b.signed := by
    unfold signed
    exact continuous_snd.inner (b.continuous_G.comp continuous_fst)
  apply (hv.add (h1.const_mul (2*b.β))).mono' hc.measurable.aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  change ‖⟪z.2,b.G z.1⟫‖ ≤ ‖z.2‖^2+2*b.β*b.W z.1
  rw [Real.norm_eq_abs]
  have hb := b.beta_pos
  have hh := hn z.1
  have hs : ⟪z.2,b.G z.1⟫^2 ≤ ‖z.2‖^2 * (2*b.β*b.W z.1) :=
    (b.model _).slope hb hn z.1 z.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [hs,sq_nonneg (‖z.2‖^2-2*b.β*b.W z.1),sq_nonneg ⟪z.2,b.G z.1⟫]

/-- A stationary two-time position law, weighted at the initial coordinate,
and the speed second moment at the covering time. -/
structure Transition (m : Measure E) (ρ : Measure E) (ν : Measure (E × E)) (d : ℝ) : Prop where
  pair : ∃ K : Measure (E × E), K.map Prod.fst = law m b.U ∧ K.map Prod.snd = law m b.U ∧
    (K.withDensity (fun z => ρ.rnDeriv (law m b.U) z.1)).map Prod.snd = ν.map Prod.fst
  speed : (∫ z, ‖z.2‖^2 ∂ν) = d

theorem cover {ρ : Measure E} {ν : Measure (E × E)} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure (law m b.U)]
    {d : ℝ} (hd : 1 ≤ d) (hi : Integrable b.U m) (hz : 0 < ∫ x, b.U x ∂m)
    (hr : ρ ≪ law m b.U)
    (hri : Integrable (fun x => (ρ.rnDeriv (law m b.U) x).toReal) ρ)
    (h : b.Transition m ρ ν d) :
    Moments.Cover m b.U b.W ρ ν b.signed (fun z => ‖z.2‖) d b.β
      (∫ x, b.W x ∂ρ) (∫ z, b.signed z ∂ν) := by
  have : IsProbabilityMeasure (ν.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  obtain ⟨⟨x,hx⟩,hn,hu⟩ := b.center hi
  have hw : Continuous b.W :=
    (continuous_iff_continuousAt.mpr (fun x => (b.smooth.1 x).continuousAt)).sub continuous_const
  have hg := (Moments.partition m b.measurable hw.measurable hz (b.model _).convex
    hx (exp_pos _) hu).1
  obtain ⟨K,h1,h2,h3⟩ := h.pair
  obtain ⟨ha,hf,he⟩ := Moments.regular h1 h2 h3 hr hri
  have hlast := Moments.energy_integrable hw.measurable hn hg ha hf
  have hv : Integrable (fun z => ‖z.2‖^2) ν :=
    Integrable.of_integral_ne_zero (by rw [h.speed]; linarith)
  exact ⟨rfl,rfl,Moments.energy_integrable hw.measurable hn hg hr hri,
    hlast,ha,hf,⟨K,h1,h2,he⟩,b.slope_integrable hn hlast hv,hv,h.speed,
    fun z => ⟨hn _,(b.model _).slope b.beta_pos hn z.1 z.2⟩⟩

end Blocks
end BPS
