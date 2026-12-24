module

public import BPS.Thinning

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : Blocks E D} {G : Measure E} [IsProbabilityMeasure G]
    {γ h : ℝ} {F : Score E} {J : E → ℝ → ℕ → ℝ}

@[expose] noncomputable def proposedScore (b : Blocks E D) (F : Score E)
    (x v : E) (h : ℝ) (n : ℕ) (u : ℝ) :=
  ∫⁻ w, ENNReal.ofReal (F (x+u • v) (b.mark x v u w) (h-u) (n+1)) ∂Stream.uniform

@[expose] noncomputable def refreshScore (G : Measure E) (F : Score E)
    (x v : E) (h : ℝ) (n : ℕ) (u : ℝ) :=
  ∫⁻ v', ENNReal.ofReal (F (x+u • v) v' (h-u) (n+1)) ∂G

omit [IsProbabilityMeasure G] in
theorem Test.proposed_meas (hf : b.Test G γ F J) (x v : E) (h : ℝ) (n : ℕ) :
    Measurable (b.proposedScore F x v h n) := by
  apply Measurable.lintegral_prod_right
  have hmark : Measurable (fun z : ℝ × ℝ => b.mark x v z.1 z.2) :=
    b.meas_mark.comp ((measurable_const (a := (x,v))).prodMk measurable_id)
  exact hf.meas.ennreal_ofReal.comp (show Measurable (fun z : ℝ × ℝ =>
    ((x+z.1 • v,b.mark x v z.1 z.2),h-z.1,n+1)) by fun_prop)

theorem Test.refresh_meas (hf : b.Test G γ F J) (x v : E) (h : ℝ) (n : ℕ) :
    Measurable (refreshScore G F x v h n) := by
  apply Measurable.lintegral_prod_right
  exact hf.meas.ennreal_ofReal.comp (show Measurable (fun z : ℝ × E =>
    ((x+z.1 • v,z.2),h-z.1,n+1)) by fun_prop)

theorem Test.average (hf : b.Test G γ F J) (x v : E) (h : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    (∫⁻ w, ENNReal.ofReal (score F (b.select x v h n p.1 p.2 w.1 w.2))
      ∂Stream.uniform.prod G) =
      Race.choose h (ENNReal.ofReal (F (x+h • v) v 0 n)) (refreshScore G F x v h n)
        (b.proposedScore F x v h n) p := by
  unfold select Race.choose
  split_ifs
  · simp [score]
  · have hm : Measurable (fun y => ENNReal.ofReal (F (x+p.1 • v) y (h-p.1) (n+1))) :=
      hf.meas.ennreal_ofReal.comp (show Measurable (fun y : E =>
        ((x+p.1 • v,y),h-p.1,n+1)) by fun_prop)
    unfold score refreshScore
    rw [← lintegral_map hm measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
  · have hm : Measurable (fun w => ENNReal.ofReal
        (F (x+p.2 • v) (b.mark x v p.2 w) (h-p.2) (n+1))) :=
      hf.meas.ennreal_ofReal.comp (show Measurable (fun w : ℝ =>
        ((x+p.2 • v,b.mark x v p.2 w),h-p.2,n+1)) from
          (measurable_const.prodMk (b.meas_mark.comp ((measurable_const (a := (x,v))).prodMk
            ((measurable_const (a := p.2)).prodMk measurable_id)))).prodMk measurable_const)
    unfold score proposedScore
    rw [← lintegral_map hm measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

omit [BorelSpace E] [IsProbabilityMeasure G] in
theorem Test.split (hf : b.Test G γ F J) (hg : 0 < γ) (x v : E) (n : ℕ) {u : ℝ}
    (hu : u ∈ Ioc 0 h) :
    let r := Race.upper ⟪v,b.G x⟫ (b.β*‖v‖^2) u
    0 ≤ b.branches γ F J x v h n u ∧
    ENNReal.ofReal γ * refreshScore G F x v h n u +
      ENNReal.ofReal r * b.proposedScore F x v h n u =
      ENNReal.ofReal (b.branches γ F J x v h n u) := by
  let z := x+u • v
  let r := Race.upper ⟪v,b.G x⟫ (b.β*‖v‖^2) u
  let l := b.rate (z,v)
  have hl : 0 ≤ l := le_max_right _ _
  have hr : 0 ≤ r-l := by
    have he := (b.envelope (x+u • v,v) hu.1.le).1
    simp only [excess,add_sub_cancel_right] at he
    exact he
  have hp (w) := hf.pos z w (h-u) (n+1) (sub_nonneg.mpr hu.2)
  have hj := hf.fresh z (h-u) (n+1)
  have hj' : 0 ≤ J z (h-u) (n+1) := by rw [← hj.2]; exact integral_nonneg hp
  have h1 := mul_nonneg hg.le hj'
  have h2 := mul_nonneg hl (hp (Geometry.reflect (b.G z) v))
  have h3 := mul_nonneg hr (hp v)
  refine ⟨add_nonneg (add_nonneg h1 h2) h3,?_⟩
  have he : refreshScore G F x v h n u = ENNReal.ofReal (J z (h-u) (n+1)) := by
    rw [← hj.2,ofReal_integral_eq_lintegral_ofReal hj.1 (ae_of_all _ hp)]
    rfl
  have hc := Race.coin hl (sub_nonneg.mp hr)
    (ENNReal.ofReal (F z (Geometry.reflect (b.G z) v) (h-u) (n+1)))
    (ENNReal.ofReal (F z v (h-u) (n+1)))
  have hh : b.proposedScore F x v h n u =
      ∫⁻ w, if w*r < l then ENNReal.ofReal (F z (Geometry.reflect (b.G z) v) (h-u) (n+1))
        else ENNReal.ofReal (F z v (h-u) (n+1)) ∂Stream.uniform := by
    unfold proposedScore mark
    apply lintegral_congr
    intro w
    split <;> simp_all only [z,r,l]
  rw [he,hh,hc]
  unfold branches
  dsimp only
  rw [ENNReal.ofReal_add (add_nonneg h1 h2) h3,ENNReal.ofReal_add h1 h2,
    ENNReal.ofReal_mul hg.le,ENNReal.ofReal_mul hl,ENNReal.ofReal_mul hr,add_assoc]

end BPS.Blocks
