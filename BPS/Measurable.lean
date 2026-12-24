module

public import BPS.Slices

/-! Measurability of horizontal and ellipsoidal slice densities via the closed
epigraph. All projections below are σ-compact; no measurable selection is used. -/

public section
open Set Real MeasureTheory Function
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] (b : Blocks E D)

theorem continuous_f : Continuous b.f := by
  apply LipschitzWith.continuous (K := ⟨|b.L|,abs_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,dist_eq_norm,abs_le]
  have hh := b.lip y x
  rw [norm_sub_rev] at hh
  have hu := mul_le_mul_of_nonneg_right (le_abs_self b.L) (norm_nonneg (x-y))
  change -(|b.L| * ‖x-y‖) ≤ _ ∧ _ ≤ |b.L| * ‖x-y‖
  constructor <;> linarith [b.lip x y]

def ClosedEpi : Prop := IsClosed {p : E × ℝ | p.1 ∈ b.S ∧ b.h p.1 ≤ p.2}

theorem epi_isClosed (he : b.ClosedEpi) :
    IsClosed {p : E × ℝ | p.1 ∈ b.S ∧ b.h p.1 ≤ p.2} := he

def cut (δ a : ℝ) : Set ((E × ℝ) × E × ℝ) := {p |
  0 ≤ p.2.2 ∧ ‖p.1.1-p.2.1‖^2+p.2.2^2 ≤ (b.scale*p.1.2)^2 ∧
  p.2.1 ∈ b.S ∧ b.h p.2.1 ≤ δ*p.2.2 - (b.f (b.K p.1.1)+Moreau.quad b.α b.o p.1.1) - log a}

theorem closed_cut (he : b.ClosedEpi) (δ a : ℝ) : IsClosed (b.cut δ a) := by
  have hf := b.continuous_f
  unfold ClosedEpi at he
  unfold cut Moreau.quad
  have hw : IsClosed {p : (E × ℝ) × E × ℝ | 0 ≤ p.2.2} :=
    isClosed_le continuous_const (by fun_prop)
  have hr : IsClosed {p : (E × ℝ) × E × ℝ |
      ‖p.1.1-p.2.1‖^2+p.2.2^2 ≤ (b.scale*p.1.2)^2} := isClosed_le (by fun_prop) (by fun_prop)
  have hh := he.preimage (f := fun p : (E × ℝ) × E × ℝ =>
    (p.2.1,δ*p.2.2 - (b.f (b.K p.1.1)+b.α*‖p.1.1-b.o‖^2/2) - log a)) (by fun_prop)
  exact hw.inter (hr.inter hh)

theorem criterion {a δ w : ℝ} (ha : 0 < a) (x z : E) :
    a ≤ exp (δ*w) * b.raw x z ↔
    b.h z ≤ δ*w - (b.f (b.K x)+Moreau.quad b.α b.o x) - log a := by
  rw [raw, ← exp_add,← log_le_iff_le_exp ha]
  constructor <;> intro h <;> linarith

theorem preimage {a δ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ δ) :
    (uncurry (b.slice δ)) ⁻¹' (Ioi a) =
    ⋃ q : {r : ℚ // a < (r : ℝ)}, Prod.fst '' b.cut δ (q.val : ℝ) := by
  ext ⟨x,t⟩
  have hb : BddAbove (b.levels δ x t) := by
    have e : b.levels δ x t = b.levels δ x |t| := by
      simp only [levels,mul_pow,sq_abs]
    rw [e]
    exact b.bounded hd (abs_nonneg _) x
  change a < sSup (b.levels δ x t) ↔ _
  rw [lt_csSup_iff hb ⟨0,Or.inl rfl⟩, mem_iUnion]
  constructor
  · rintro ⟨u,hu,hau⟩
    rcases hu with rfl|⟨z,hz,w,hw,hc,rfl⟩
    · exact (not_lt_of_ge ha hau).elim
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hau
    exact ⟨⟨q,hq⟩,((x,t),z,w),⟨hw,hc,hz,(b.criterion (ha.trans_lt hq) x z).mp hq'.le⟩,rfl⟩
  · rintro ⟨q,⟨⟨y,r⟩,z,w⟩,⟨hw,hc,hz,h⟩,e⟩
    change (y,r) = (x,t) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨_,Or.inr ⟨z,hz,w,hw,hc,rfl⟩,
      q.property.trans_le ((b.criterion (ha.trans_lt q.property) y z).mpr h)⟩

theorem measurable_slice [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (he : b.ClosedEpi) {δ : ℝ} (hd : 0 ≤ δ) : Measurable (uncurry (b.slice δ)) := by
  apply measurable_of_Ioi
  intro a
  rcases lt_or_ge a 0 with ha|ha
  · have h : (uncurry (b.slice δ)) ⁻¹' (Ioi a) = univ := by
      ext ⟨x,t⟩
      have heq : b.slice δ x t = b.slice δ x |t| := by
        simp only [slice,levels,mul_pow,sq_abs]
      simp only [mem_preimage,uncurry_apply_pair,mem_Ioi,mem_univ,iff_true,heq]
      exact ha.trans_le ((b.nonneg x _ (abs_nonneg t)).trans (b.sandwich hd (abs_nonneg t) x).1)
    rw [h]
    exact MeasurableSet.univ
  rw [b.preimage ha hd]
  apply MeasurableSet.iUnion
  intro q
  have hs : IsSigmaCompact (b.cut δ (q.val : ℝ)) :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr (b.closed_cut he _ _).sigmaCompactSpace
  obtain ⟨C,hC,e⟩ := hs.image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion (fun n => (hC n).isClosed.measurableSet)

end BPS.Blocks
