module

public import BPS.Sampling
public import Mathlib.Probability.Independence.InfinitePi

/-! Construct a fresh endpoint uniform and the entire stream of retries. -/

public section
open MeasureTheory ProbabilityTheory Set
namespace BPS.Stream

variable {S E : Type*} [MeasurableSpace S] [MeasurableSpace E] (Q : Measure S)
    [IsProbabilityMeasure Q]

@[expose] noncomputable def uniform : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
instance uniform_probability : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform]

@[expose] noncomputable def trials := Measure.infinitePi (fun _ : ℕ => Q.prod uniform)
instance trials_probability : IsProbabilityMeasure (trials Q) := by unfold trials; infer_instance

@[expose] def record (i : ℕ) (ω : ℕ → S × ℝ) := ω i

theorem law (i : ℕ) : (trials Q).map (record i) = Q.prod uniform :=
  Measure.infinitePi_map_eval (fun _ : ℕ => Q.prod uniform) i

theorem independent : iIndepFun record (trials Q) := by
  have hm : ∀ i, Measurable (record (S := S) i) := fun i => measurable_pi_apply i
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  change (trials Q).map id = _
  rw [Measure.map_id]
  simp_rw [law]
  rfl

omit [IsProbabilityMeasure Q] in
theorem marked {Y : S → E} (hy : Measurable Y) :
    (Q.prod uniform).map (fun z => (Y z.1,z.2)) = (Q.map Y).prod uniform := by
  simpa [Prod.map_def] using (Measure.map_prod_map Q uniform hy (measurable_id (α := ℝ))).symm

theorem cost {f : S → ℝ} (hf : Measurable f) (hi : Integrable f Q) :
    Integrable (fun z => f z.1) (Q.prod uniform) ∧
    (∫ z, f z.1 ∂Q.prod uniform) = ∫ z, f z ∂Q := by
  constructor
  · apply (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp
    simpa using hi
  rw [integral_fun_fst,probReal_univ,one_smul]

end BPS.Stream
