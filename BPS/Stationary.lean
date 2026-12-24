module

public import BPS.Tape

/-! The two-time position coupling comes from the same simulation tape.
Only stationarity of the position marginal at the requested time is used. -/

public section
open MeasureTheory ProbabilityTheory Set
namespace BPS.Blocks

variable {E : Type*} [MeasurableSpace E] {ρ μ G : Measure E}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure G] {γ : ℝ}

theorem coupling (hg : 0 < γ) (hr : ρ ≪ μ) {Y : Tape E → E} (hy : Measurable Y)
    (hinv : (tape μ G hg).map Y = μ) :
    ∃ K : Measure (E × E), K.map Prod.fst = μ ∧ K.map Prod.snd = μ ∧
      (K.withDensity (fun z => ρ.rnDeriv μ z.1)).map Prod.snd = (tape ρ G hg).map Y := by
  let f := fun w : Tape E => (w.1.1,Y w)
  have hf : Measurable f := measurable_fst.fst.prodMk hy
  refine ⟨(tape μ G hg).map f,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hf]
    change (tape μ G hg).map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,tape,Measure.map_fst_prod,
      measure_univ,one_smul,Measure.map_fst_prod,measure_univ,one_smul]
  · rw [Measure.map_map measurable_snd hf]
    exact hinv
  have hu : tape ρ G hg = (tape μ G hg).withDensity (fun w => ρ.rnDeriv μ w.1.1) := by
    have hm := Measure.measurable_rnDeriv ρ μ
    rw [tape,tape,← prod_withDensity_left (show Measurable (fun z : E × E => ρ.rnDeriv μ z.1) from hm.comp measurable_fst),
      ← prod_withDensity_left hm,Measure.withDensity_rnDeriv_eq ρ μ hr]
  ext A hA
  rw [Measure.map_apply measurable_snd hA,withDensity_apply _ (measurable_snd hA),
    setLIntegral_map (measurable_snd hA) (show Measurable (fun z : E × E => ρ.rnDeriv μ z.1) from
      (Measure.measurable_rnDeriv ρ μ).comp measurable_fst) hf,
    hu,Measure.map_apply hy hA,withDensity_apply _ (hy hA)]
  rfl

end BPS.Blocks
