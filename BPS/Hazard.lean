module

public import BPS.Clock
public import BPS.Shell

/-! Algorithm 1: exact candidate clock for the delayed positive-part rate. -/

public section
open Filter Set MeasureTheory Real
open scoped Topology
namespace BPS.Clock

theorem positive_square (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0)^2) (2*max x 0) x := by
  rcases lt_trichotomy x 0 with hn|rfl|hp
  · rw [max_eq_right hn.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with y hy
    simp [max_eq_right hy.le]
  · rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope]
    have hc : Tendsto (fun y : ℝ => max y 0) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa using (show Continuous (fun y : ℝ => max y 0) by
        fun_prop).continuousWithinAt (s := {(0:ℝ)}ᶜ) (x := 0) |>.tendsto
    apply hc.congr'
    refine Eventually.of_forall fun y => ?_
    rw [slope_def_field,sub_zero,max_self]
    rcases le_total y 0 with h|h
    · simp [max_eq_right h]
    rcases h.eq_or_lt with h|h
    · simp [← h]
    rw [max_eq_left h.le]
    field_simp
    rw [max_eq_left h.le]
    ring
  · rw [max_eq_left hp.le]
    have hh : HasDerivAt (fun y => y^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
    apply hh.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with y hy
    simp [max_eq_left hy.le]

@[expose] noncomputable def hazard (s b t : ℝ) :=
  ∫ u in (0:ℝ)..t, max (s+b*u) 0

theorem integrated {b : ℝ} (hb : 0 < b) (s t : ℝ) :
    hazard s b t = ((max (s+b*t) 0)^2 - (max s 0)^2)/(2*b) := by
  let F := fun u => (max (s+b*u) 0)^2/(2*b)
  have hd (u : ℝ) : HasDerivAt F (max (s+b*u) 0) u := by
    have hu : HasDerivAt (fun z => s+b*z) b u := by
      simpa using (((hasDerivAt_id' u).const_mul b).const_add s)
    convert (((positive_square _).comp u hu).div_const (2*b)) using 1
    · rfl
    · field_simp
  rw [hazard,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((show Continuous (fun u => max (s+b*u) 0) by fun_prop).intervalIntegrable _ _)]
  simp only [F,mul_zero,add_zero,sub_div]

theorem reached {s b E : ℝ} (hb : 0 < b) (he : 0 < E) (t : ℝ) :
    time s b E ≤ t ↔ E ≤ hazard s b t := by
  obtain ⟨_,hi⟩ := inverse (s := s) hb he
  rw [integrated hb]
  have hp : 0 < s+b*time s b E := by
    by_contra! hn
    rw [max_eq_right hn] at hi
    have hh := (eq_div_iff (show 2*b ≠ 0 by positivity)).mp hi.symm
    nlinarith [sq_nonneg (max s 0)]
  rw [max_eq_left hp.le] at hi
  conv_rhs => lhs; rw [← hi]
  constructor
  · intro h
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_sub (pow_le_pow_left₀ hp.le ((show s+b*time s b E ≤ s+b*t by nlinarith).trans
      (le_max_left _ _)) 2) le_rfl
  · intro h
    have hh := (div_le_div_iff_of_pos_right (show 0 < 2*b by positivity)).mp h
    by_contra! hn
    have hu : max (s+b*t) 0 < s+b*time s b E := max_lt (by nlinarith) hp
    nlinarith [le_max_right (s+b*t) (0:ℝ)]

theorem first_hit {s b E : ℝ} (hb : 0 < b) (he : 0 < E) :
    IsLeast {t | 0 ≤ t ∧ E ≤ hazard s b t} (time s b E) :=
  ⟨⟨(inverse hb he).1.le,(reached hb he _).mp le_rfl⟩,
    fun t ht => (reached hb he t).mpr ht.2⟩

theorem stationary {E : ℝ} (he : 0 < E) : {t | 0 ≤ t ∧ E ≤ hazard 0 0 t} = ∅ := by
  ext t
  simp [hazard,he.not_ge]

theorem survival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → ℝ} {b : ℝ} (hb : 0 < b) (s : ℝ)
    (he : ∀ᵐ ω ∂P, 0 < E ω) (hexp : ∀ z, 0 ≤ z → P.real {ω | z < E ω} = exp (-z))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < time s b (E ω)} = exp (-hazard s b t) := by
  have hn : 0 ≤ hazard s b t := by
    rw [hazard,intervalIntegral.integral_of_le ht]
    exact integral_nonneg (fun _ => le_max_right _ _)
  rw [← hexp _ hn,measureReal_def,measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [he] with ω hω
  exact not_le.symm.trans (((reached (s := s) hb hω t).not).trans not_le)

end BPS.Clock
