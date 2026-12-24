module

public import BPS.Orthant
public import BPS.Shell
public import Mathlib.MeasureTheory.Integral.Pi

/-! Orthant lower bound without a product assumption. A sign symmetrization
preserves Lebesgue mass and all unused coordinate comparisons. -/

@[expose] public section
open Real Set MeasureTheory
namespace BPS.Orthant
variable {d : ℕ}

noncomputable def flip (i : Fin d) (x : Fin d → ℝ) (j : Fin d) :=
  if j = i then -x j else x j

theorem flip_preserves (i : Fin d) : MeasurePreserving (flip i) := by
  apply volume_preserving_pi (f := fun j (t : ℝ) => if j = i then -t else t)
  intro j
  by_cases h : j = i
  · simpa [h] using (Measure.measurePreserving_neg (volume : Measure ℝ))
  simp only [h,ite_false]
  exact MeasurePreserving.id _

noncomputable def bell (a t : ℝ) := exp (-(a*t^2/2))
noncomputable def factor (a b t : ℝ) := max (bell a t) (2*bell b t)

noncomputable def term (a b : ℝ) (s : Finset (Fin d)) (i : Fin d) (t : ℝ) :=
  if i ∈ s then factor a b t else bell a t

def PairBound (b : ℝ) (s : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) :=
  ∀ i ∉ s, ∀ x, 2 * bell b (x i) * f (Function.update x i 0) ≤ f x + f (flip i x)

theorem pair_step {b : ℝ} {s : Finset (Fin d)} {f : (Fin d → ℝ) → ℝ}
    (hf : PairBound b s f) (i : Fin d) :
    PairBound b (insert i s) (fun x => f x + f (flip i x)) := by
  intro j hj x
  obtain ⟨hji,hjs⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
  have ha : flip i (Function.update x j 0) = Function.update (flip i x) j 0 := by
    funext l
    by_cases h : l = j
    · subst l; simp [flip,hji]
    simp [flip,Function.update_of_ne h]
  have hb : flip j (flip i x) = flip i (flip j x) := by
    funext l
    simp only [flip]
    split_ifs <;> rfl
  have he := hf j hjs (flip i x)
  rw [hb,show flip i x j = x j by simp [flip,hji]] at he
  dsimp only
  rw [ha,mul_add]
  linarith only [he,hf j hjs x]

theorem product_step {a b : ℝ} {s : Finset (Fin d)} {f : (Fin d → ℝ) → ℝ}
    (hf : PairBound b s f) (hn : ∀ x, 0 ≤ f x)
    (hp : ∀ x : Fin d → ℝ, (∀ j ∉ s, 0 ≤ x j) → (∏ j, term a b s j (x j)) ≤ f x)
    {i : Fin d} (hi : i ∉ s) (x : Fin d → ℝ) (hx : ∀ j ∉ insert i s, 0 ≤ x j) :
    (∏ j, term a b (insert i s) j (x j)) ≤ f x + f (flip i x) := by
  let P := ∏ j ∈ Finset.univ.erase i, term a b s j (x j)
  have eq (r : Finset (Fin d)) (y : Fin d → ℝ)
      (hr : ∀ j, j ≠ i → (j ∈ r ↔ j ∈ s)) (hy : ∀ j, j ≠ i → y j = x j) :
      (∏ j, term a b r j (y j)) = term a b r i (y i) * P := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    simp only [term,hr j hj',hy j hj']
  have hpos (j : Fin d) (hj : j ≠ i) (hs : j ∉ s) : 0 ≤ x j :=
    hx j (by simp [hj,hs])
  have e := eq s x (fun _ _ => Iff.rfl) (fun _ _ => rfl)
  have e' := eq s (flip i x) (fun _ _ => Iff.rfl) (fun j hj => by simp [flip,hj])
  have e₀ := eq s (Function.update x i 0) (fun _ _ => Iff.rfl)
    (fun _ hj => Function.update_of_ne hj _ _)
  rw [eq _ _ (fun j hj => by simp [hj]) (fun _ _ => rfl)]
  simp only [term,hi,ite_false,Finset.mem_insert_self,ite_true,Function.update_self] at e e' e₀ ⊢
  rw [show bell a 0 = 1 by simp [bell],one_mul] at e₀
  unfold factor
  rcases le_total (2 * bell b (x i)) (bell a (x i)) with h|h
  · rw [max_eq_left h]
    rcases le_total 0 (x i) with hu|hu
    · rw [← e]
      refine (hp x ?_).trans (le_add_of_nonneg_right (hn _))
      intro j hj
      by_cases hji : j = i
      · exact hji.symm ▸ hu
      exact hpos j hji hj
    · rw [show bell a (x i) = bell a (flip i x i) by simp [flip,bell],← e']
      refine (hp _ ?_).trans (le_add_of_nonneg_left (hn _))
      intro j hj
      by_cases hji : j = i
      · subst j; simp [flip,hu]
      simpa [flip,hji] using hpos j hji hj
  · rw [max_eq_right h,← e₀]
    refine le_trans (mul_le_mul_of_nonneg_left (hp _ ?_)
      (show 0 ≤ 2*bell b (x i) by unfold bell; positivity)) (hf i hi x)
    intro j hj
    by_cases hji : j = i
    · subst j; simp
    rw [Function.update_of_ne hji]
    exact hpos j hji hj


theorem symmetrize {a b : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) (hm : PairBound b ∅ f)
    (hd : ∀ x : Fin d → ℝ, (∀ j, 0 ≤ x j) → (∏ j, bell a (x j)) ≤ f x)
    (s : Finset (Fin d)) :
    ∃ g : (Fin d → ℝ) → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧ PairBound b s g ∧
      (∫ x, g x) = 2^s.card * ∫ x, f x ∧
      ∀ x : Fin d → ℝ, (∀ j ∉ s, 0 ≤ x j) → (∏ j, term a b s j (x j)) ≤ g x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨f,hi,hn,hm,by simp,fun x hx => ?_⟩
    simpa [term] using hd x (by simpa using hx)
  | @insert i s hs ih =>
    obtain ⟨g,hg,hn',hm',he,hp⟩ := ih
    have hflip := flip_preserves i
    have hgi : Integrable (fun x => g (flip i x)) := hflip.integrable_comp_of_integrable hg
    refine ⟨fun x => g x + g (flip i x),hg.add hgi,fun x => add_nonneg (hn' x) (hn' _),
      pair_step hm' i,?_,product_step hm' hn' hp hs⟩
    have heq : (∫ x, g (flip i x)) = ∫ x, g x := by
      have he' := integral_map hflip.measurable.aemeasurable
        (show AEStronglyMeasurable g (volume.map (flip i)) by
          rw [hflip.map_eq]; exact hg.aestronglyMeasurable)
      rw [hflip.map_eq] at he'
      exact he'.symm
    dsimp only
    rw [integral_add hg hgi,heq,he,Finset.card_insert_of_notMem hs,pow_succ]
    ring

/-- The d-dimensional integral in the proof of Theorem 5.1(b). The two hypotheses
are pointwise comparisons, and apply to nonseparable, nonconvex densities. -/
theorem mass {a b : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) (hm : PairBound b ∅ f)
    (hd : ∀ x : Fin d → ℝ, (∀ j, 0 ≤ x j) → (∏ j, bell a (x j)) ≤ f x) :
    (∫ u in Ioi (0:ℝ), factor a b u)^d ≤ ∫ x, f x := by
  obtain ⟨g,hg,_,_,he,hp⟩ := symmetrize hi hn hm hd Finset.univ
  let G := fun x : Fin d → ℝ => ∏ j, factor a b |x j|
  have hG : Continuous G := by unfold G factor bell; fun_prop
  have hle (x) : G x ≤ g x := by
    simpa [G,term,factor,bell] using hp x (by simp)
  have ig : Integrable G := hg.mono' hG.measurable.aestronglyMeasurable (ae_of_all _ fun x => by
    have hn' : 0 ≤ G x := Finset.prod_nonneg fun _ _ =>
      le_trans (exp_pos _).le (le_max_left _ _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn']
    exact hle x)
  have h := (integral_mono ig hg hle).trans_eq he
  unfold G at h
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => factor a b |t|),
    integral_comp_abs,mul_pow,Fintype.card_fin,Finset.card_univ,Fintype.card_fin] at h
  exact le_of_mul_le_mul_left h (by positivity)

end BPS.Orthant
