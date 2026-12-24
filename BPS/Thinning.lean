module

public import BPS.Draw

/-! Average the thinning mark without dividing by a zero upper intensity. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Race

theorem coin {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) (y z : ℝ≥0∞) :
    ENNReal.ofReal r * (∫⁻ w, if w*r < l then y else z ∂Stream.uniform) =
      ENNReal.ofReal l*y + ENNReal.ofReal (r-l)*z := by
  rcases (hl.trans hr).eq_or_lt with he|he
  · simp [← he,show l = 0 by linarith]
  let p := l/r
  have hp := div_nonneg hl he.le
  have hp' : p ≤ 1 := (div_le_iff₀ he).mpr (by simpa using hr)
  have heq : Stream.uniform (Iio p) = ENNReal.ofReal p := by
    have hh : Iio p ∩ Ioc 0 1 = Ioo 0 p := by
      ext t
      simp only [mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo]
      constructor
      · exact fun h => ⟨h.2.1,h.1⟩
      exact fun h => ⟨h.2,h.1,h.2.le.trans hp'⟩
    rw [Stream.uniform,Measure.restrict_apply measurableSet_Iio,hh,volume_Ioo,sub_zero]
  have hc : Stream.uniform (Iio p)ᶜ = ENNReal.ofReal (1-p) := by
    rw [prob_compl_eq_one_sub measurableSet_Iio,heq,ENNReal.ofReal_sub _ hp,ENNReal.ofReal_one]
  have h (w : ℝ) : (if w*r < l then y else z) =
      (Iio p).indicator (fun _ => y) w + (Iio p)ᶜ.indicator (fun _ => z) w := by
    by_cases hw : w ∈ Iio p
    · simp only [indicator,mem_compl_iff,hw,not_true_eq_false,↓reduceIte,add_zero,(lt_div_iff₀ he).mp (show w < l/r from hw)]
    · simp only [indicator,mem_compl_iff,hw,not_false_eq_true,↓reduceIte,zero_add,show ¬w*r < l from mt (lt_div_iff₀ he).mpr hw]
  simp_rw [h]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Iio),
    lintegral_indicator_const measurableSet_Iio,lintegral_indicator_const measurableSet_Iio.compl,
    heq,hc,mul_add,mul_comm y,mul_comm z,← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul he.le,← ENNReal.ofReal_mul he.le,
    show r*p=l from mul_div_cancel₀ _ he.ne',mul_sub,mul_one,
    show r*p=l from mul_div_cancel₀ _ he.ne']

end BPS.Race
