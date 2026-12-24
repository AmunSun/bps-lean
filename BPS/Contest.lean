module

public import BPS.Waiting

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace BPS.Race

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {h : ℝ} {a f b g : ℝ → ℝ}

theorem Waiting.before (w : Waiting P h a f) {F : ℝ → ℝ≥0∞}
    (hm : Measurable F) :
    (∫⁻ t, if t < h then F t else 0 ∂P) =
      ∫⁻ t in Ioc 0 h, ENNReal.ofReal (f t) * F t := by
  have he : (fun t => if t < h then F t else 0) =ᵐ[P] (Ioc 0 h).indicator F := by
    have hh := w.atom (show h ∈ Icc 0 h from ⟨w.horizon,le_rfl⟩)
    filter_upwards [w.positive,ae_iff.mpr (show P {t | ¬t ≠ h} = 0 by simpa using hh)] with t ht he
    simp [indicator,ht,le_iff_lt_or_eq,he]
  rw [lintegral_congr_ae he,lintegral_indicator measurableSet_Ioc,w.restrict,
    lintegral_withDensity_eq_lintegral_mul _ w.density.measurable.ennreal_ofReal hm]
  rfl

theorem Waiting.win (w : Waiting P h a f)
    {F : ℝ → ℝ≥0∞} (hm : Measurable F) {D : ℝ → Set ℝ}
    (hd : ∀ t, MeasurableSet (D t))
    (ht : ∀ t ∈ Icc 0 h, Q (D t) = ENNReal.ofReal (b t))
    (hs : Measurable (fun t => Q (D t))) :
    (∫⁻ u, ∫⁻ t, if u < h then (D u).indicator (fun _ => F u) t else 0 ∂Q ∂P) =
      ∫⁻ u in Ioc 0 h, ENNReal.ofReal (f u)*(F u*ENNReal.ofReal (b u)) := by
  have he (u) : (∫⁻ t, if u < h then (D u).indicator (fun _ => F u) t else 0 ∂Q) =
      if u < h then F u*Q (D u) else 0 := by
    by_cases hu : u < h
    · simp [hu,lintegral_indicator_const (hd _)]
    simp [hu]
  simp_rw [he]
  rw [w.before (F := fun u => F u * Q (D u)) (hm.mul hs)]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only
  rw [ht u ⟨hu.1.le,hu.2⟩]

@[expose] noncomputable def choose (h : ℝ) (z : ℝ≥0∞) (F G : ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  if h ≤ min p.1 p.2 then z else if p.1 ≤ p.2 then F p.1 else G p.2

theorem contest (w : Waiting P h a f) (v : Waiting Q h b g)
    {F G : ℝ → ℝ≥0∞} (hm : Measurable F) (hn : Measurable G) (z : ℝ≥0∞) :
    (∫⁻ p, choose h z F G p ∂P.prod Q) =
      z * ENNReal.ofReal (a h) * ENNReal.ofReal (b h) +
      ∫⁻ u in Ioc 0 h, ENNReal.ofReal (f u)*(F u*ENNReal.ofReal (b u)) +
        ENNReal.ofReal (g u)*(G u*ENNReal.ofReal (a u)) := by
  let Z := (Ici h ×ˢ Ici h).indicator (fun _ => z)
  let A := fun p : ℝ × ℝ => if p.1 < h then (Ici p.1).indicator (fun _ => F p.1) p.2 else 0
  let B := fun p : ℝ × ℝ => if p.2 < h then (Ioi p.2).indicator (fun _ => G p.2) p.1 else 0
  have mz : Measurable Z := (measurable_const (a := z)).indicator (measurableSet_Ici.prod measurableSet_Ici)
  have ma : Measurable A := by
    unfold A indicator
    simp only [mem_Ici]
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      (Measurable.ite (measurableSet_le measurable_fst measurable_snd) (hm.comp measurable_fst)
        measurable_const) measurable_const
  have mb : Measurable B := by
    unfold B indicator
    simp only [mem_Ioi]
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (hn.comp measurable_snd)
        measurable_const) measurable_const
  have he : choose h z F G = fun p => Z p + (A p + B p) := by
    funext p
    obtain ⟨r,c⟩ := p
    simp only [Z,A,B,choose,indicator,mem_prod,mem_Ici,mem_Ioi,le_min_iff]
    by_cases hr : h ≤ r <;> by_cases hc : h ≤ c <;> by_cases hd : r ≤ c <;>
      simp [hr,hc,hd,lt_iff_not_ge] <;> linarith
  have hci : Measurable (fun u => Q (Ici u)) :=
    (show Antitone (fun u => Q (Ici u)) from fun _ _ h => measure_mono (Ici_subset_Ici.mpr h)).measurable
  have hoi : Measurable (fun u => P (Ioi u)) :=
    (show Antitone (fun u => P (Ioi u)) from fun _ _ h => measure_mono (Ioi_subset_Ioi h)).measurable
  have ht (t) (ht : t ∈ Icc 0 h) : P (Ioi t) = ENNReal.ofReal (a t) := by
    rw [← w.tail _ ht,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hc : Continuous b := continuous_iff_continuousAt.mpr fun t => (v.deriv t).continuousAt
  erw [he,lintegral_add_left mz,lintegral_add_left ma,
    lintegral_indicator_const (measurableSet_Ici.prod measurableSet_Ici),
    Measure.prod_prod,w.closed ⟨w.horizon,le_rfl⟩,v.closed ⟨v.horizon,le_rfl⟩,
    lintegral_prod _ ma.aemeasurable,lintegral_prod_symm' _ mb,
    lintegral_add_left (w.density.measurable.ennreal_ofReal.mul (hm.mul hc.measurable.ennreal_ofReal))]
  rw [mul_assoc]
  congr 1
  exact congrArg₂ (· + ·)
    (w.win hm (fun _ => measurableSet_Ici) (fun _ => v.closed) hci)
    (v.win hn (fun _ => measurableSet_Ioi) ht hoi)

end BPS.Race
