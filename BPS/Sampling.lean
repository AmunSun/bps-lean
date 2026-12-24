module

public import BPS.Restart
public import BPS.Endpoint

/-! The actual uniform test and the output of a sequence of independent restarts. -/

public section

open MeasureTheory ProbabilityTheory Set Real
namespace BPS.Sampling

variable {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace E]
  {P : Measure Ω} {Q : Measure S} {ν μ π₀ : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure π₀]
  {X : ℕ → Ω → S} {Y : S → E} {u : S → ℝ} {p : E → ℝ}

/-- A record includes the proposed endpoint Y and a fresh uniform u.
No independence between Y and the cost of generating it is needed. -/
def accept (Y : S → E) (u : S → ℝ) (p : E → ℝ) : Set S := {z | u z ≤ p (Y z)}

omit [IsProbabilityMeasure Q] in
theorem coin (hy : Measurable Y) (hu : Measurable u)
    (hl : Q.map (fun z => (Y z, u z)) = ν.prod (volume.restrict (Ioc (0:ℝ) 1)))
    (hp : Measurable p) (hw : ∀ x, p x ∈ Icc (0:ℝ) 1)
    {A : Set E} (hA : MeasurableSet A) :
    Q.real (accept Y u p ∩ Y ⁻¹' A) = ∫ x in A, p x ∂ν := by
  let D : Set (E × ℝ) := {z | z.2 ≤ p z.1} ∩ Prod.fst ⁻¹' A
  have hd : MeasurableSet D :=
    (measurableSet_le measurable_snd (hp.comp measurable_fst)).inter (measurable_fst hA)
  have heq : accept Y u p ∩ Y ⁻¹' A = (fun z => (Y z, u z)) ⁻¹' D := rfl
  let σ := volume.restrict (Ioc (0:ℝ) 1)
  have : IsFiniteMeasure σ := by
    unfold σ
    exact isFiniteMeasure_restrict.mpr (by simp)
  rw [heq, ← map_measureReal_apply (hy.prodMk hu) hd, hl, ← integral_indicator_one hd,
    integral_prod _ (show Integrable (D.indicator (1 : E × ℝ → ℝ)) (ν.prod σ) from
      (integrable_const (1:ℝ)).indicator hd), ← integral_indicator hA]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ A
  · have he : (fun v : ℝ => D.indicator (1 : E × ℝ → ℝ) (x,v)) =
        (Iic (p x)).indicator (1 : ℝ → ℝ) := by
      funext v
      by_cases hv : v ≤ p x <;> simp [D, hx, hv]
    change (∫ y, D.indicator (1 : E × ℝ → ℝ) (x,y) ∂volume.restrict (Ioc (0:ℝ) 1)) = _
    rw [he, integral_indicator_one measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic,
      Iic_inter_Ioc_of_le (hw x).2, Real.volume_real_Ioc_of_le (hw x).1, sub_zero,
      indicator_of_mem hx]
  · simp [D, hx]

/-- No abstract "law of the accepted draw" is supplied. An output event means the
first successful record has its proposed endpoint in A. -/
theorem output (hi : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, P.map (X i) = Q) (hy : Measurable Y) (hu : Measurable u)
    (hcoin : Q.map (fun z => (Y z, u z)) = ν.prod (volume.restrict (Ioc (0:ℝ) 1)))
    (hp : Measurable p) (hw : ∀ x, p x ∈ Icc (0:ℝ) 1)
    (hb : 0 < ∫ x, p x ∂ν) {cost : S → ℝ} (hf : Measurable cost)
    (hfi : Integrable cost Q) (hn : ∀ z, 0 ≤ cost z) :
    let s := accept Y u p
    let b := ∫ x, p x ∂ν
    P.real (Restart.first X s s) = 1 ∧
    (∫ ω, Restart.total X s (fun _ => 1) ω ∂P) = 1/b ∧
    (∫ ω, Restart.total X s cost ω ∂P) = (∫ z, cost z ∂Q)/b ∧
    ∀ A : Set E, MeasurableSet A →
      P.real (Restart.first X s (s ∩ Y ⁻¹' A)) = (∫ x in A, p x ∂ν)/b := by
  have hs : MeasurableSet (accept Y u p) := measurableSet_le hu (hp.comp hy)
  have hv : Q.real (accept Y u p) = ∫ x, p x ∂ν := by
    simpa using coin hy hu hcoin hp hw MeasurableSet.univ
  have hpos := hv.symm ▸ hb
  refine ⟨Restart.termination hi hm hl hs hpos, ?_, ?_, ?_⟩
  · rw [Restart.expected hi hm hl hs hpos measurable_const (integrable_const _) (fun _ => zero_le_one),
      integral_const, probReal_univ, one_smul, hv]
  · rw [Restart.expected hi hm hl hs hpos hf hfi hn, hv]
  · intro A hA
    rw [Restart.first_law hi hm hl hs hpos (hs.inter (hy hA)) inter_subset_left,
      coin hy hu hcoin hp hw hA, hv]

end BPS.Sampling
