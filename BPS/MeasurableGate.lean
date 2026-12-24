module

public import BPS.Gate

/-! A measurable upper rate needs no smoothness in the age or anchor. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {ρ γ T : ℝ}
namespace Gate
variable (a : Gate b ρ)

/-- Any measurable rate on nonnegative ages has a locally integrable
extension. No behavior of the clock before the anchor matters. -/
noncomputable def ofRate (w : ℝ → Phase E → ℝ) (hm : Measurable (Function.uncurry w))
    (hl : ∀ z t, 0 ≤ t → b.rate (fly t z) ≤ w t z)
    (hu : ∀ z t, 0 ≤ t → w t z - b.rate (fly t z) ≤ ρ*‖z.2‖^2*t) : b.Gate ρ where
  upper t z := if 0 ≤ t then w t z else 0
  regular := Measurable.ite (measurableSet_le measurable_const measurable_fst) hm measurable_const
  along z s t := by
    have h : Continuous (fun u => b.rate (fly u z) + ρ*‖z.2‖^2*u) := by
      have := b.rate_cont
      unfold fly
      fun_prop
    apply (h.intervalIntegrable s t).mono_fun
    · exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (hm.comp (measurable_id.prodMk measurable_const)) measurable_const).aestronglyMeasurable
    apply ae_of_all
    intro u
    dsimp only
    split_ifs with h
    · rw [Real.norm_of_nonneg ((le_max_right _ _).trans (hl z u h)),Real.norm_eq_abs]
      exact (show w u z ≤ b.rate (fly u z) + ρ*‖z.2‖^2*u from by linarith [hu z u h]).trans (le_abs_self _)
    simp
  dominates z t h := by simpa [h] using hl z t h
  slack z t h := by simpa [h] using hu z t h

end Gate
end BPS.Blocks
