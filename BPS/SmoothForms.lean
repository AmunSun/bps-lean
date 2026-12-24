module

public import BPS.TransportLimit
public import BPS.CoreForms
public import BPS.Flight

/-! Both sharp constants and all directional identities on the smooth phase graph. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open Weighted Flow Parity Filter
open scoped Topology
variable [IsProbabilityMeasure (law volume b.U)] {a d : ℝ}

/-- A single centered point of the smooth adjoint graph. The same position
approximation controls both the flight form and the jump test. -/
theorem smooth_forms (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (hd : 1 ≤ d) (hdim : d = (Module.finrank ℝ E : ℝ))
    (ho : b.PhaseWeak (Flight.refresh d a) b.phaseOne 0)
    {g G : b.VelL} (hw : (g,√a • G) ∈ b.smoothGraph (Flight.refresh d a))
    (hg : (∫ z, g z ∂b.phaseLaw) = 0) :
    ∃ R B C : b.VelL, ‖R‖ ≤ transport d * ‖push b.position_map g‖ ∧
      ‖C‖ ≤ bounce d * ‖push b.position_map g‖ ∧
      Forms (b.coreState a g R B C) (transport d + Parity.rate d) (fderiv ℝ b.normForm g G)
        (fderiv ℝ (b.mixForm a) g G) (fderiv ℝ (b.gradForm a) g G) := by
  obtain ⟨hw,φ,hf,hk,he⟩ := hw
  let e := stdOrthonormalBasis ℝ E
  have heq : (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) = d := by
    rw [Fintype.card_fin,← hdim]
  have hd' := hd.trans_eq heq.symm
  have hp : (∫ x, push b.position_map g x ∂law volume b.U) = 0 := by
    simpa only [preimage_univ,setIntegral_univ,hg] using push_integral b.position_map g MeasurableSet.univ
  obtain ⟨u,hu,hL,hJ,hlim,hlimJ⟩ := b.poisson_sequence e ha hpi hz hp
  obtain ⟨S,B,C,hs,hB,_,hc,_,hcross⟩ := b.core_bounce e ha hpi hd' hz _ u hu hL hlim hJ hlimJ
    hf.continuous hk he
  obtain ⟨R,hr,hR⟩ := b.transport_limit e ha hpi hz hd' hw hk he hs u hu hL hlim
  have hf' := b.core_forms ha hpi hz ho hw (hf.of_le (by simp)) hk he hs hB hcross hR
  rw [Flight.refresh,mul_div_cancel_right₀ _ (sqrt_pos.mpr ha).ne'] at hf'
  rw [heq] at hr hc
  exact ⟨R,B,C,hr,hc,hf'⟩

end BPS.Blocks
