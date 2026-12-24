module

public import BPS.CrossClock
public import BPS.Hazard

/-! Evaluating and inverting a crossing-clock segment with cached data. -/
@[expose] public section
open Real MeasureTheory Set
open scoped RealInnerProductSpace
namespace BPS.Denoise
open Blocks

theorem wall_piece {x v l r : ℝ} (h : v ≠ 0 → -x/v ∉ Ioo l r) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ t ∈ Icc l r,
    v * min (x+t*v) 0 = v * min (x+l*v) 0 + q*(t-l) := by
  by_cases hv : v = 0
  · exact ⟨0,le_rfl,by simp [hv]⟩
  have h0 : -x/v * v = -x := div_mul_cancel₀ _ hv
  have hp : (∀ t ∈ Icc l r, x+t*v ≤ 0) ∨ (∀ t ∈ Icc l r, 0 ≤ x+t*v) := by
    have hh : -x/v ≤ l ∨ r ≤ -x/v := by
      by_contra! hh
      exact h hv hh
    rcases lt_or_gt_of_ne hv with h₁|h₁ <;> rcases hh with h₂|h₂
    · left; intro t ht; nlinarith [mul_le_mul_of_nonpos_right (h₂.trans ht.1) h₁.le]
    · right; intro t ht; nlinarith [mul_le_mul_of_nonpos_right (ht.2.trans h₂) h₁.le]
    · right; intro t ht; nlinarith [mul_le_mul_of_nonneg_right (h₂.trans ht.1) h₁.le]
    · left; intro t ht; nlinarith [mul_le_mul_of_nonneg_right (ht.2.trans h₂) h₁.le]
  rcases hp with h|h
  · refine ⟨v^2,sq_nonneg _,fun t ht => ?_⟩
    rw [min_eq_left (h t ht),min_eq_left (h l ⟨le_rfl,ht.1.trans ht.2⟩)]
    ring
  refine ⟨0,le_rfl,fun t ht => ?_⟩
  rw [min_eq_right (h t ht),min_eq_right (h l ⟨le_rfl,ht.1.trans ht.2⟩)]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (u : OrthonormalBasis (Fin (n+1)) ℝ E)
    (z : Phase E) {l r k : ℝ}

noncomputable def cuts : Finset ℝ := by
  classical
  exact ((Finset.univ.filter (fun i => ⟪u i,z.2⟫ ≠ 0)).image
    (fun i => -⟪u i,z.1⟫ / ⟪u i,z.2⟫)).filter (0 < ·)

theorem cuts_card : (cuts u z).card ≤ n+1 := by
  unfold cuts
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem crossing_piece (s : ℝ) (hk : 0 ≤ k) (hz : z.2 ≠ 0) (hl : 0 ≤ l)
    (h : ∀ t ∈ cuts u z, t ∉ Ioo l r) :
    ∃ a b : ℝ, 0 < b ∧ ∀ t ∈ Icc l r,
      crossing u k s z t = max (a+b*(t-l)) 0 := by
  have hc (i : Fin (n+1)) (hv : ⟪u i,z.2⟫ ≠ 0) :
      -⟪u i,z.1⟫ / ⟪u i,z.2⟫ ∉ Ioo l r := by
    intro ht
    apply h _ _ ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩,hl.trans_lt ht.1⟩
  choose q hq hq' using fun i => wall_piece (hc i)
  refine ⟨s + 5*‖z.2‖^2*l + (wallFlight u k z l - wallFlight u k z 0),
    5*‖z.2‖^2 + k*∑ i, q i,?_,?_⟩
  · exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg hk (Finset.sum_nonneg fun i _ => hq i))
  intro t ht
  unfold crossing wallFlight wall
  simp_rw [fun i => hq' i t ht,Finset.sum_add_distrib,← Finset.sum_mul]
  congr 1
  ring

theorem clock_segment (s : ℝ) (hk : 0 ≤ k) (hz : z.2 ≠ 0) (hl : 0 ≤ l)
    (h : ∀ t ∈ cuts u z, t ∉ Ioo l r) :
    ∃ a b : ℝ, 0 < b ∧ ∀ t ∈ Icc 0 (r-l),
      (∫ w in (0:ℝ)..t, crossing u k s z (l+w)) =
        ((max (a+b*t) 0)^2 - (max a 0)^2)/(2*b) ∧
      ∀ e : ℝ, 0 < e → (Clock.time a b e ≤ t ↔
        e ≤ ∫ w in (0:ℝ)..t, crossing u k s z (l+w)) := by
  obtain ⟨a,b,hb,hp⟩ := crossing_piece u z s hk hz hl h
  refine ⟨a,b,hb,fun t ht => ?_⟩
  have hi : (∫ w in (0:ℝ)..t, crossing u k s z (l+w)) = Clock.hazard a b t := by
    apply intervalIntegral.integral_congr
    intro w hw
    rw [uIcc_of_le ht.1] at hw
    dsimp only
    rw [hp (l+w) ⟨by linarith [hw.1],by linarith [hw.2,ht.2]⟩,add_sub_cancel_left]
  rw [hi]
  exact ⟨Clock.integrated hb a t, fun _ he => Clock.reached hb he t⟩

theorem still_clock (k s t : ℝ) (hz : z.2 = 0) :
    crossing u k s z t = max s 0 := by
  simp [crossing,wallFlight,wall,hz]

end BPS.Denoise
