module

public import BPS.OrthantConstant

/-! Theorem 5.1, in Euclidean coordinates. Smoothness is stated with
line derivatives and the squared Euclidean gradient distance. -/
@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
namespace BPS.Orthant
variable {d : ℕ} {a b : ℝ} {U : (Fin d → ℝ) → ℝ} {G : (Fin d → ℝ) → Fin d → ℝ}

structure Smooth (U : (Fin d → ℝ) → ℝ) (G : (Fin d → ℝ) → Fin d → ℝ) (b : ℝ) : Prop where
  lines : ∀ (x v : Fin d → ℝ) (t : ℝ),
    HasDerivAt (fun s : ℝ => U (fun j => x j+s*v j))
      (∑ j, G (fun i => x i+t*v i) j * v j) t
  lip : ∀ x y, (∑ j, (G x j-G y j)^2) ≤ b^2 * ∑ j, (x j-y j)^2

theorem Smooth.descent (h : Smooth U G b) (hb : 0 < b) (x y : Fin d → ℝ) :
    U y ≤ U x + ∑ j, (G x j*(y j-x j) + b*(y j-x j)^2/2) := by
  let v := fun j => y j-x j
  let X := fun t : ℝ => fun j => x j+t*v j
  let A := ∑ j, G x j*v j
  let B := ∑ j, (v j)^2
  let F := fun t : ℝ => U (X t) - (A*t+b*B*t^2/2)
  have hd (t : ℝ) : HasDerivAt F ((∑ j, G (X t) j*v j) - (A+b*B*t)) t := by
    have ht := hasDerivAt_id' t
    convert (h.lines x v t).sub ((ht.const_mul A).add
      (((ht.pow 2).const_mul (b*B)).div_const 2)) using 1
    unfold X
    ring
  have hm : AntitoneOn F (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0 < t := by rwa [interior_Ici,mem_Ioi] at ht
    rw [(hd t).deriv,sub_nonpos]
    have hl := h.lip (X t) x
    have he : (∑ j, (X t j-x j)^2) = t^2*B := by
      simp [X,mul_pow,Finset.mul_sum,B]
    rw [he] at hl
    have aux : 2*(b*t)*((∑ j, G (X t) j*v j)-A) ≤
        (∑ j, (G (X t) j-G x j)^2) + (b*t)^2*B := by
      unfold A B
      rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      linarith only [sq_nonneg ((G (X t) j-G x j)-b*t*v j)]
    apply le_of_mul_le_mul_left _ (show 0 < 2*(b*t) by positivity)
    linarith only [hl,aux]
  have he := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) (show (1:ℝ) ∈ Ici 0 by simp) zero_le_one
  have h1 : X 1 = y := by ext j; simp [X,v]
  have h0 : X 0 = x := by ext j; simp [X]
  simp only [F,h1,h0,mul_one,one_pow,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,
    add_zero,sub_zero] at he
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
  change U y ≤ U x + (A + b*B/2)
  linarith

theorem smooth_barrier (hd : d ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (h : Smooth U G b) (hi : Integrable (fun x => exp (-U x)))
    (dom : ∀ x : Fin d → ℝ, (∀ j, 0 ≤ x j) → U x ≤ ∑ j, a*(x j)^2/2) :
    let M := (∫ x, exp (-U x)) / (Z a)^d
    let κ := b/a
    0.582 < gain ∧
    (1+gain/√κ)^d ≤ M ∧ (gain / (M^((d:ℝ)⁻¹)-1))^2 ≤ κ ∧
    (∀ C, 1 < C → M ≤ C → ((d:ℝ)*gain/(C-1))^2 ≤ κ) ∧
    ((∀ x, (∀ j, 0 ≤ x j) → ∀ j, x j = 0 → 0 ≤ G x j) →
      (1+1/√κ)^d ≤ M ∧ (1 / (M^((d:ℝ)⁻¹)-1))^2 ≤ κ) := by
  obtain ⟨hg,hs⟩ := barrier_mass ha hb hi dom G (h.descent hb)
  have hc : 0 < gain := by linarith [gain_gt]
  exact ⟨gain_gt,hg,invert hd (by positivity) hc hg,
    fun _ hC hm => quadratic hc (by positivity) hC (hg.trans hm),
    fun s => ⟨hs s,invert hd (by positivity) one_pos (hs s)⟩⟩

end BPS.Orthant
