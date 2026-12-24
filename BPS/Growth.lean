module

public import BPS.Proposal
public import BPS.Surface
public import BPS.PerimeterGrowth

/-! Two direct mass estimates. Neither uses Prékopa nor first variation.
The general perimeter route remains available as the first alternative. -/

public section
open MeasureTheory Set Real
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ E]
  [CompleteSpace D] [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)

/-- Full domain and a Lipschitz residual, with the algorithm's P. -/
def GlobalLip : Prop :=
  (∀ x, x ∈ b.S) ∧ ∀ x z, b.h x - b.h z ≤ b.P * ‖x-z‖

/-- Quantitative ball for the split potential. For an indicator and
a unit sublevel ball, the sufficient choice is P ≥ (d+1)/r. -/
def BallBound : Prop :=
  ∃ (c : E) (r H M : ℝ), 0 < r ∧
    (∀ z, ‖z-c‖ ≤ r → z ∈ b.S ∧ b.h z ≤ H) ∧
    (∀ y ∈ b.S, M ≤ b.base y + b.h y) ∧
    (Module.finrank ℝ E : ℝ) + (b.base c + H - M) ≤ r*b.P

def Growth : Prop :=
  ∀ t, 0 ≤ t → (∫ x, b.A x t) ≤ (∫ x, b.A x 0) * exp (t*(b.scale*b.P))

omit [CompleteSpace D] in
theorem lip_growth (hl : b.GlobalLip) (hi : ∀ t, 0 ≤ t → Integrable (fun x => b.A x t)) :
    b.Growth := by
  intro t ht
  rw [mul_comm,← integral_const_mul]
  refine integral_mono (hi t ht) ((hi 0 le_rfl).const_mul _) ?_
  intro x
  apply csSup_le (show (b.levels 0 x t).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro v (rfl|⟨z,hz,w,hw,hc,rfl⟩)
  · exact mul_nonneg (exp_pos _).le (b.nonneg _ _ le_rfl)
  dsimp only
  rw [zero_mul,exp_zero,one_mul,target,ite_eq_left (hl.1 x),raw,raw,← exp_add,exp_le_exp]
  have he : ‖x-z‖ ≤ b.scale*t :=
    le_of_sq_le_sq (by linarith [sq_nonneg w]) (mul_nonneg b.scales.1.le ht)
  linarith only [hl.2 x z,mul_le_mul_of_nonneg_left he b.hp.le]

omit [CompleteSpace D] in
theorem ball_growth (hb : b.BallBound) (hz : 0 < ∫ x, b.A x 0)
    (hi : ∀ t, 0 ≤ t → Integrable (fun x => b.A x t)) : b.Growth := by
  obtain ⟨c,r,H,M,hr,hball,hmin,hsize⟩ := hb
  intro t ht
  rcases ht.eq_or_lt with he|he
  · simp [← he]
  let k := b.scale*t/r
  let d := Module.finrank ℝ E
  let Z := ∫ x, b.A x 0
  let g := b.base c+H-M
  let F := fun x => b.A ((1+k)⁻¹ • (x+k • c)) 0
  have hs := b.scales.1
  have hk : 0 < k := by unfold k; positivity
  have hkr : k*r = b.scale*t := div_mul_cancel₀ _ hr.ne'
  have hj : (∫ x, F x) = (1+k)^d * Z := by
    have h := integral_add_right_eq_self (μ := volume) (fun x => b.A ((1+k)⁻¹ • x) 0) (k • c)
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => b.A x 0)
      (by positivity : 0 ≤ 1+k),smul_eq_mul] at h
    exact h
  have hf : Integrable F := Integrable.of_integral_ne_zero
    (hj.trans_ne (mul_pos (by positivity) hz).ne')
  have hu : (∫ x, b.A x t) ≤ ∫ x, exp (k*g)*F x := by
    refine integral_mono (hi t he.le) (hf.const_mul _) ?_
    intro x
    apply csSup_le (show (b.levels 0 x t).Nonempty from ⟨0,Or.inl rfl⟩)
    rintro y (rfl|⟨z,hz',w,hw,hc,rfl⟩)
    · exact mul_nonneg (exp_pos _).le (b.nonneg _ _ le_rfl)
    rw [zero_mul,exp_zero,one_mul]
    apply b.pullback hball hmin hk hz'
    rw [hkr]
    exact le_of_sq_le_sq (by linarith [sq_nonneg w]) (by positivity)
  have h1 : (1+k)^d ≤ exp (d*k) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp k]) d
  rw [integral_const_mul,hj,← mul_assoc,mul_comm _ Z] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ hz.le)
  refine (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  change (d:ℝ)+g ≤ r*b.P at hsize
  linarith only [mul_le_mul_of_nonneg_left hsize hk.le,congrArg (fun y => y*b.P) hkr]

/-- For the two direct certificates no surface or integral inequality is needed. -/
structure Direct : Prop where
  epi : b.ClosedEpi
  positive : 0 < ∫ x, b.A x 0
  lower : ∃ M, ∀ y ∈ b.S, M ≤ b.base y + b.h y
  control : b.GlobalLip ∨ b.BallBound

theorem direct_geometry (h : b.Direct) :
    Reading.Geometry volume b.A b.U (b.scale*b.P) := by
  obtain ⟨M,hm⟩ := h.lower
  have hi := b.finite h.epi h.positive hm
  have ht : b.Growth := h.control.elim (fun hl => b.lip_growth hl hi)
    (fun hb => b.ball_growth hb h.positive hi)
  exact ⟨⟨mul_nonneg b.scales.1.le b.hp.le,b.scales.2.1⟩,b.measurable_slice h.epi le_rfl,
    b.nonneg,hi,b.grows,h.positive,ht,b.measurable,b.dominates,b.witness⟩

theorem direct_proposal (h : b.Direct) :
    Integrable b.U ∧ 0 < (∫ x, b.U x) ∧
    (∫ x, b.U x) ≤ 2*√(exp 1)*(∫ x, b.A x 0) := by
  have g := b.direct_geometry h
  exact Shell.of_growth g.scale.1 g.scale.2 g.measurable g.nonneg g.finite g.grows
    g.positive g.growth g.proposal g.dominates g.prox

omit [CompleteSpace D] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem indicator_ball {c : E} {r M : ℝ} (hr : 0 < r)
    (hS : ∀ z ∈ b.S, b.h z = 0)
    (hl : ∀ y ∈ b.S, M ≤ b.base y)
    (hc : ∀ y, ‖y-c‖ ≤ r → y ∈ b.S ∧ b.base y ≤ M+1)
    (hp : ((Module.finrank ℝ E : ℝ)+1)/r ≤ b.P) : b.BallBound := by
  refine ⟨c,r,0,M,hr,fun z hz => ⟨(hc z hz).1,(hS _ (hc z hz).1).le⟩,?_,?_⟩
  · intro y hy
    rw [hS _ hy,add_zero]
    exact hl _ hy
  linarith only [(hc c (by simpa using hr.le)).2,(div_le_iff₀ hr).mp hp]

/-- The perimeter proof applies to arbitrary convex domains. The direct
certificates give an alternative when a perimeter bound is unavailable. -/
@[expose] def MassInput := b.PerimeterData ∨ b.Direct

theorem certified (h : b.MassInput) :
    ∃ t, Reading.Geometry volume b.A b.U t := by
  rcases h with h|h
  · exact ⟨_,b.perimeter_geometry h⟩
  exact ⟨_,b.direct_geometry h⟩

end BPS.Blocks
