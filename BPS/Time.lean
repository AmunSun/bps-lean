module

public import BPS.Tape
public import BPS.Gaussian

/-! Time changes used in the nonnegative renewal integrals. -/

public section
open MeasureTheory Set
open scoped ENNReal
namespace BPS.Time

theorem restrict (h : ℝ) :
    volume.restrict (Ioc (0:ℝ) h) = volume.restrict (Ioo 0 h) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

theorem reflect (h : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo 0 h, f (h-t)) = ∫⁻ t in Ioo 0 h, f t := by
  rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self ((Ioo 0 h).indicator f) h]
  apply lintegral_congr
  intro t
  simp [indicator,sub_pos,and_comm]

theorem shift (u h : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo 0 (h-u), f (u+t)) = ∫⁻ t in Ioo u h, f t := by
  rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo,
    ← lintegral_add_left_eq_self ((Ioo u h).indicator f) u]
  apply lintegral_congr
  intro t
  simp [indicator,lt_sub_iff_add_lt']

theorem triangle (h : ℝ) (f : ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ u in Ioo 0 h, ∫⁻ v in Ioo 0 (h-u), f u v) =
      ∫⁻ t in Ioo 0 h, ∫⁻ u in Ioo 0 t, f u (t-u) := by
  let H := fun u t => if u < t then f u (t-u) else 0
  have hm : Measurable (Function.uncurry H) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hf.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))) measurable_const
  have he (u) (hu : u ∈ Ioo 0 h) :
      (∫⁻ v in Ioo 0 (h-u), f u v) = ∫⁻ t in Ioo 0 h, H u t := by
    have hx : Ioi u ∩ Ioo 0 h = Ioo u h := by
      ext v
      simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu.1.trans h.1,h.2⟩⟩
    have hh := shift u h (fun t => f u (t-u))
    simp only [add_sub_cancel_left] at hh
    rw [hh,← hx,← Measure.restrict_restrict measurableSet_Ioi,← lintegral_indicator measurableSet_Ioi]
    rfl
  rw [setLIntegral_congr_fun measurableSet_Ioo he,lintegral_lintegral_swap hm.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hx : Iio t ∩ Ioo 0 h = Ioo 0 t := by
    ext u
    simp only [mem_inter_iff,mem_Iio,mem_Ioo]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  dsimp only
  rw [← hx,← Measure.restrict_restrict measurableSet_Iio,← lintegral_indicator measurableSet_Iio]
  rfl

theorem slice (h : ℝ) (f : ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ t in Ioo 0 h, ∫⁻ u in Ioo 0 t, f u (t-u)) =
      ∫⁻ v in Ioo 0 h, ∫⁻ u in Ioo 0 (h-v), f u v := by
  rw [triangle h (fun v u => f u v) (hf.comp measurable_swap)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t _
  exact ((reflect t (fun u => f u (t-u))).symm.trans (by simp))

theorem variable_time {X : Type*} [MeasurableSpace X] {g : X → ℝ → ℝ≥0∞} {t : X → ℝ}
    (hg : Measurable (Function.uncurry g)) (ht : Measurable t) :
    Measurable (fun x => ∫⁻ u in Ioo 0 (t x), g x u) := by
  simp_rw [← lintegral_indicator measurableSet_Ioo]
  apply Measurable.lintegral_prod_right
  exact hg.indicator ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (ht.comp measurable_fst)))

end BPS.Time
