module

public import BPS.PerimeterSweep
public import BPS.Proposal

/-!
A translation comparison of density superlevels. Both sides of a hard
constraint are covered; no differentiation at the boundary is required.
-/

public section
open MeasureTheory Set Real Filter Submodule
open scoped ENNReal Topology InnerProductSpace

namespace BPS.Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem sweep_gain {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    {A W : Set E} (ha : MeasurableSet A)
    {f F g : E → ℝ} (hf : Measurable f) (hF : Measurable F)
    (if' : IntegrableOn f A) (iF : IntegrableOn F A)
    (ig : IntegrableOn g W (surface E)) (nf : ∀ x, 0 ≤ f x) (nF : ∀ x, 0 ≤ F x)
    (ng : ∀ x, 0 ≤ g x)
    (hc : ∀ s : ℝ, 0 < s → Convex ℝ {x | s < F x})
    (hshift : ∀ x ∈ A, f x ≤ F (x - t • u))
    (hwall : ∀ x ∈ A, ∃ a : ℝ, x - a • u ∈ W ∧ f x ≤ g (x - a • u)) :
    (∫ x in A, f x) ≤ (∫ x in A, F x) + t * ∫ x in W, g x ∂surface E := by
  have nnf : 0 ≤ᵐ[volume.restrict A] f := ae_of_all _ nf
  have nnF : 0 ≤ᵐ[volume.restrict A] F := ae_of_all _ nF
  have nng : 0 ≤ᵐ[(surface E).restrict W] g := ae_of_all _ ng
  have hn : 0 ≤ t * ∫ x in W, g x ∂surface E := mul_nonneg ht (integral_nonneg ng)
  have hn' : 0 ≤ ∫ x in A, F x := integral_nonneg nF
  have hm : Measurable (fun s : ℝ => volume.restrict A {x | s < F x}) :=
    Antitone.measurable (fun _ _ h => measure_mono (fun _ hx => lt_of_le_of_lt h hx))
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hn' hn)).mp
  rw [ENNReal.ofReal_add hn' hn,ENNReal.ofReal_mul ht,
    ofReal_integral_eq_lintegral_ofReal if' nnf,ofReal_integral_eq_lintegral_ofReal iF nnF,
    ofReal_integral_eq_lintegral_ofReal ig nng,
    lintegral_eq_lintegral_meas_lt _ nnf if'.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ nnF iF.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ nng ig.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left hm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hfs : MeasurableSet {x | s < f x} := measurableSet_lt measurable_const hf
  have hFs : MeasurableSet {x | s < F x} := measurableSet_lt measurable_const hF
  rw [Measure.restrict_apply hfs,Measure.restrict_apply hFs]
  let J := ({x | s < f x} ∩ A) \ {x | s < F x}
  have hu' : {x | s < f x} ∩ A ⊆ ({x | s < F x} ∩ A) ∪ J := by
    intro x hx
    by_cases h : s < F x
    · exact Or.inl ⟨h,hx.2⟩
    exact Or.inr ⟨hx,h⟩
  refine (measure_mono hu').trans ((measure_union_le _ _).trans
    (add_le_add le_rfl ?_))
  refine (sweep (W := {x | s < g x} ∩ W) hu ht (hc s hs)
    ((hfs.inter ha).diff hFs) ?_ ?_).trans
    (mul_le_mul_of_nonneg_left (Measure.le_restrict_apply _ _) bot_le)
  · intro x hx
    exact ⟨hx.2,lt_of_lt_of_le hx.1.1 (hshift x hx.1.2)⟩
  intro x hx
  obtain ⟨a,hw,he⟩ := hwall x hx.1.2
  exact ⟨a,lt_of_lt_of_le hx.1.1 he,hw⟩

end BPS.Perimeter

namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] (b : Blocks E D)

theorem level_convex (s : ℝ) (hs : 0 < s) : Convex ℝ {x | s < b.A x 0} := by
  have he (x : E) : s < b.A x 0 ↔ x ∈ b.S ∧ b.base x + b.h x < -log s := by
    rw [target]
    split
    next hx =>
      change s < exp (-(b.base x + b.h x)) ↔ _
      rw [← log_lt_log_iff hs (exp_pos _),log_exp,and_iff_right hx]
      constructor <;> intro h <;> linarith
    next hx => simp [hx,hs.not_gt]
  intro x hx y hy a c ha hc hac
  obtain ⟨hx,hx'⟩ := (he x).mp hx
  obtain ⟨hy,hy'⟩ := (he y).mp hy
  have hm := b.base_convex.2 (mem_univ x) (mem_univ y) ha hc hac
  have hn := b.convex.2 hx hy ha hc hac
  simp only [smul_eq_mul] at hm hn
  refine (he _).mpr ⟨b.convex.1 hx hy ha hc hac,?_⟩
  rcases ha.eq_or_lt with he|ha'
  · rw [← he,zero_add] at hac
    simpa [← he,hac] using hy'
  linarith only [hm,hn,mul_lt_mul_of_pos_left hx' ha',mul_le_mul_of_nonneg_left hy'.le hc,
    congrArg (fun t => t*log s) hac]

/-- The translated inner ball is required locally only. Convexity
of both blocks handles the distortion of the weight. -/
theorem inward_shift {x v : E} {r G H M t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (ht' : b.scale*t ≤ r/2)
    (hball : ∀ w, ‖w-(x-r • v)‖ ≤ r → w ∈ b.S ∧ b.h w ≤ H)
    (hbase : b.base (x-r • v) ≤ G)
    (hmin : ∀ y ∈ b.S, M ≤ b.base y + b.h y) :
    b.A x t ≤ exp ((2*b.scale*t/r) * |G+H-M|) *
      b.A (x - (b.scale*t) • v) 0 := by
  let a := b.scale*t/r
  let y := x - (b.scale*t) • v
  have hp := b.scales.1
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith)
  have hab : 0 ≤ 1-a := by linarith
  have hav : a*r = b.scale*t := div_mul_cancel₀ _ hr.ne'
  have hey : (1-a) • x + a • (x-r • v) = y := by
    calc
      _ = x - (a*r) • v := by module
      _ = y := by rw [hav]
  apply csSup_le (show (b.levels 0 x t).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro q (rfl|⟨z,hz,w,hw,hc,rfl⟩)
  · exact mul_nonneg (exp_pos _).le (b.nonneg _ _ le_rfl)
  let p := (x-r • v) + a⁻¹ • ((1-a) • (x-z))
  have hp' := hball p (by
    unfold p
    rw [add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hab,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,hav]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith : 1-a ≤ 1)).trans ?_
    exact le_of_sq_le_sq (by linarith [sq_nonneg w]) (by positivity))
  have hey' : (1-a) • z + a • p = y := by
    unfold p
    rw [smul_add a,smul_inv_smul₀ ha.ne',← hey]
    module
  have hc1 := b.convex.1 hz hp'.1 hab ha.le (by ring : 1-a+a = 1)
  have hc2 := b.convex.2 hz hp'.1 hab ha.le (by ring : 1-a+a = 1)
  have hc3 := b.base_convex.2 (mem_univ x) (mem_univ (x-r • v)) hab ha.le
    (by ring : 1-a+a = 1)
  rw [hey'] at hc1 hc2
  rw [hey] at hc3
  simp only [smul_eq_mul] at hc2 hc3
  have h1 : (1-a) * (b.base y + b.h y - (b.base x + b.h z)) ≤ a * (G+H-M) := by
    linarith only [hc2,hc3,mul_le_mul_of_nonneg_left hbase ha.le,
      mul_le_mul_of_nonneg_left hp'.2 ha.le,mul_le_mul_of_nonneg_left (hmin y hc1) ha.le]
  have h2 : a * (G+H-M) ≤ (1-a) * ((2*a) * |G+H-M|) := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  have h3 := le_of_mul_le_mul_left (h1.trans h2) (by linarith : 0 < 1-a)
  rw [zero_mul,exp_zero,one_mul,show 2*b.scale*t/r = 2*a by unfold a; ring]
  change b.raw x z ≤ exp _ * b.A y 0
  rw [target,ite_eq_left hc1,raw,raw,← exp_add,exp_le_exp]
  change -(b.base x + b.h z) ≤ 2*a * |G+H-M| + -(b.base y + b.h y)
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Localized mass estimate for a boundary patch, valid on the interior
and exterior at once. The projection direction may be oblique. -/
theorem boundary_gain {A W : Set E} {u : E} {r G H M L t : ℝ} {g : E → ℝ}
    (hu : ‖u‖ = 1) (hL : 0 ≤ L)
    (hr : 0 < r) (ht : 0 < t) (ht' : b.scale*t ≤ r/2)
    (he : b.ClosedEpi) (hz : 0 < ∫ x, b.A x 0)
    (hmin : ∀ y ∈ b.S, M ≤ b.base y + b.h y)
    (ha : MeasurableSet A)
    (hball : ∀ x ∈ A, ∀ w, ‖w-(x-r • (L • u))‖ ≤ r → w ∈ b.S ∧ b.h w ≤ H)
    (hbase : ∀ x ∈ A, b.base (x-r • (L • u)) ≤ G)
    (ig : IntegrableOn g W (surface E)) (ng : ∀ x, 0 ≤ g x)
    (hwall : ∀ x ∈ A, ∃ a : ℝ, x - a • u ∈ W ∧ b.A x t ≤ g (x - a • u)) :
    (∫ x in A, b.A x t) ≤ exp ((2*b.scale*t/r) * |G+H-M|) *
      ((∫ x in A, b.A x 0) + (b.scale*t*L) * ∫ x in W, g x ∂surface E) := by
  let C := exp ((2*b.scale*t/r) * |G+H-M|)
  have hC : 0 < C := exp_pos _
  have hC' : 1 ≤ C := one_le_exp_iff.mpr (by
    have hp := b.scales.1
    positivity)
  have hm (s : ℝ) : Measurable (fun x => b.A x s) :=
    (b.measurable_slice he le_rfl).comp (measurable_id.prodMk measurable_const)
  have hi := b.finite he hz hmin
  have hst := mul_nonneg (mul_nonneg b.scales.1.le ht.le) hL
  have h := Perimeter.sweep_gain hu hst ha ((hm t).div_const C) (hm 0)
    ((hi t ht.le).div_const C).integrableOn (hi 0 le_rfl).integrableOn ig
    (fun x => div_nonneg (b.nonneg x t ht.le) hC.le)
    (fun x => b.nonneg x 0 le_rfl) ng b.level_convex (by
      intro x hx
      rw [div_le_iff₀ hC,mul_comm _ C,mul_smul]
      exact b.inward_shift hr ht ht' (hball x hx) (hbase x hx) hmin) (by
      intro x hx
      obtain ⟨a,hw,he'⟩ := hwall x hx
      exact ⟨a,hw,(div_le_self (b.nonneg x t ht.le) hC').trans he'⟩)
  rw [integral_div] at h
  rw [mul_comm]
  exact (div_le_iff₀ hC).mp h

end BPS.Blocks
