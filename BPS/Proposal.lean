module

public import BPS.Interpolation
public import BPS.PrekopaLimit
public import BPS.Reading

/-! The block construction in Lemma 3.1. The localized parallel-volume
identity is stated after disintegration over the graph and vertical faces.
The surface measure must have the Euclidean normalization of (2.1). -/

public section
open MeasureTheory Set Real Filter
open scoped Topology
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ E]
  [CompleteSpace D] [MeasurableSpace E] [BorelSpace E]
  (b : Blocks E D) (m σ : Measure E)

@[expose] noncomputable def slopeDensity (x : E) := b.A x 0 * ‖gradient b.h x‖
@[expose] noncomputable def wall :=
  ∫ x in frontier (closure b.S), b.A x 0 ∂σ
@[expose] noncomputable def perimeter :=
  ((∫ x, b.slopeDensity x ∂m) + b.wall σ) / b.mass m 0 0
@[expose] noncomputable def J (δ : ℝ) :=
  b.scale * (Variation.flux m b.slopeDensity (fun x => b.A x 0) δ + b.wall σ)

/-- A local geometric input, still to be derived from the Steiner formula
and the area formula. The surface contribution is independent of δ. -/
def Patches : Prop :=
  ∀ δ ∈ Ioc (0:ℝ) 1, Nonempty (Variation.Collar (b.mass m δ) (b.J m σ δ))

omit [CompleteSpace D] in
theorem variation
    (he : b.ClosedEpi) (hz : 0 < b.mass m 0 0)
    (hi : ∀ t, 0 ≤ t → Integrable (fun x => b.A x t) m)
    (hs : Integrable b.slopeDensity m) (hc : b.Patches m σ) :
    HasDerivWithinAt (fun t => log (b.mass m 0 t))
      (b.scale*b.perimeter m σ) (Ioi 0) 0 := by
  have hlim : Tendsto (b.J m σ) (𝓝[>] 0)
      (𝓝 (b.scale * ((∫ x, b.slopeDensity x ∂m) + b.wall σ))) := by
    have hh := ((Variation.flatten hs (hi 0 le_rfl)).add_const (b.wall σ)).const_mul b.scale
    have ha : ∀ x, |b.slopeDensity x| = b.slopeDensity x :=
      fun x => abs_of_nonneg (mul_nonneg (b.nonneg x _ le_rfl) (norm_nonneg _))
    simp only [ha] at hh
    exact hh
  rw [perimeter,← mul_div_assoc]
  apply Variation.squeeze_log (F := b.mass m) (scale := b.scale) hz hlim
    (fun δ h => b.mass_zero m h.1.le) (fun δ h => (hc δ h).some.derivative)
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 ≤ t := le_of_lt ht
  exact ⟨hz.trans_le (integral_mono (hi 0 le_rfl) (hi t ht')
    (fun x => b.grows x le_rfl ht' ht')), b.ellipsoid_integral he hδ.1.le ht' (hi t ht')⟩

/-- The block hypotheses plus a localized first-variation input. σ denotes
Euclidean surface measure. Finite integrals are explicit because the real
Bochner integral is zero on nonintegrable inputs in Lean. -/
structure Data : Prop where
  epi : b.ClosedEpi
  positive : 0 < b.mass m 0 0
  lower : ∃ M, ∀ y ∈ b.S, M ≤ b.base y + b.h y
  slope : Integrable b.slopeDensity m
  boundary : IntegrableOn (fun x => b.A x 0) (frontier (closure b.S)) σ
  bound : b.perimeter m σ ≤ b.P
  patches : b.Patches m σ

variable [Measure.IsAddHaarMeasure m]

theorem geometry (h : b.Data m σ) :
    Reading.Geometry m b.A b.U (b.scale*b.perimeter m σ) := by
  obtain ⟨M,hm⟩ := h.lower
  have hi := b.finite h.epi h.positive hm
  have hw : 0 ≤ b.wall σ := integral_nonneg fun x => b.nonneg x 0 le_rfl
  have hs : 0 ≤ ∫ x, b.slopeDensity x ∂m :=
    integral_nonneg fun x => mul_nonneg (b.nonneg x 0 le_rfl) (norm_nonneg _)
  have hp : 0 ≤ b.perimeter m σ := div_nonneg (add_nonneg hs hw) h.positive.le
  have ha := b.scales
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < ∫ x, b.A x t ∂m :=
    h.positive.trans_le (integral_mono (hi 0 le_rfl) (hi t ht)
      (fun x => b.grows x (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht))
  have ht (t : ℝ) (hu : 0 ≤ t) := Mass.horizontal hpos (b.concave (PL.integral (μ := m)) h.positive hi)
    (b.variation m σ h.epi h.positive hi h.slope h.patches) hu
  exact ⟨⟨mul_nonneg ha.1.le hp,(mul_le_mul_of_nonneg_left h.bound ha.1.le).trans ha.2.1⟩,
    b.measurable_slice h.epi le_rfl,b.nonneg,hi,b.grows,h.positive,
    ht,
    b.measurable,b.dominates,b.witness⟩

theorem proposal [SFinite m] (h : b.Data m σ) :
    Integrable b.U m ∧ 0 < (∫ x, b.U x ∂m) ∧
    (∫ x, b.U x ∂m) ≤ 2*√(exp 1)*b.mass m 0 0 ∧
    (∀ x, HasGradientAt b.V (b.G x) x) ∧
    ∀ x y, ‖b.G x - b.G y‖ ≤ b.β * ‖x-y‖ := by
  have g := b.geometry m σ h
  obtain ⟨hi,hz,hu⟩ := Shell.of_growth g.scale.1 g.scale.2 g.measurable g.nonneg g.finite
    g.grows g.positive g.growth g.proposal g.dominates g.prox
  exact ⟨hi,hz,hu,b.smooth⟩

end BPS.Blocks
