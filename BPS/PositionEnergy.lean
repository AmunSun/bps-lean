module

public import BPS.PositionGraph

/-! Cutoff energy inequality for the mollified weighted divergence equation. -/

public section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace BPS.Blocks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Blocks E D)
    {γ T : ℝ}

open SecondOrder Weighted Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology
variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {k f : E → ℝ}


@[expose] noncomputable def probeWeight (p χ : E → ℝ) (x : E) :=
  χ x ^ 2 * p x * exp (b.V x)

omit [MeasurableSpace E] [BorelSpace E] in
theorem probe_part {p χ : E → ℝ} (hp : ContDiff ℝ ∞ p) (hc : SecondOrder.Test χ) (v x : E) :
    part v (b.probeWeight p χ) x = exp (b.V x) *
      (χ x^2*(part v p x + p x * b.component v x) + 2*χ x * part v χ x * p x) := by
  have ht := (hc.smooth.differentiable (by simp) x).hasFDerivAt
  have hu := (hp.differentiable (by simp) x).hasFDerivAt
  have hv := (b.smooth.1 x).hasFDerivAt
  have hd := (((ht.mul ht).mul hu).mul hv.exp).fderiv
  have he : b.probeWeight p χ = (χ*χ*p)*(fun y => exp (b.V y)) := by
    ext y
    simp [probeWeight,sq]
  rw [part,he,hd]
  have h : (InnerProductSpace.toDual ℝ E (b.G x)) v = b.component v x := real_inner_comm _ _
  simp only [part,add_apply,smul_apply,Pi.mul_apply,smul_eq_mul,h]
  ring

variable {p χ : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem probe_c1 (hp : ContDiff ℝ ∞ p) (hc : SecondOrder.Test χ) :
    ContDiff ℝ 1 (b.probeWeight p χ) :=
  (((hc.smooth.of_le (m := 1) (by simp)).pow 2).mul
    (hp.of_le (by simp))).mul b.potential_c1.exp

omit [CompleteSpace D] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem probe_compact (hc : SecondOrder.Test χ) : HasCompactSupport (b.probeWeight p χ) := by
  apply HasCompactSupport.of_support_subset_isCompact hc.compact.isCompact
  intro x hx
  apply subset_closure
  intro h
  exact hx (by simp [probeWeight,show χ x = 0 from h])

theorem compact_prod {g h : E → ℝ} (hg : Continuous g) (hk : HasCompactSupport g)
    (hh : Continuous h) : Integrable (fun x => g x * h x) := by
  apply (hg.mul hh).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hk.isCompact
  intro x hx
  apply subset_closure
  intro h'
  exact hx (by simp [show g x = 0 from h'])

theorem probe_ibp {J : E → ℝ} (hp : ContDiff ℝ ∞ p) (hc : SecondOrder.Test χ)
    (hJ : ContDiff ℝ ∞ J) (v : E) :
    (∫ x, b.probeWeight p χ x * part v J x) = -∫ x, part v (b.probeWeight p χ) x * J x := by
  have h := b.probe_c1 hp hc
  have hk := b.probe_compact (p := p) hc
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (compact_prod ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hk.fderiv_apply ℝ v) hJ.continuous)
    (compact_prod h.continuous hk (part_smooth hJ v).continuous)
    (compact_prod h.continuous hk hJ.continuous) (fun x _ => h.differentiable one_ne_zero x)
    (fun x _ => hJ.differentiable (by simp) x)

theorem probe_energy {J : ι → E → ℝ} (hp : ContDiff ℝ ∞ p) (hc : SecondOrder.Test χ)
    (hJ : ∀ i, ContDiff ℝ ∞ (J i)) (he : ∀ x, p x = ∑ i, part (e i) (J i) x)
    {M : E → ℝ} (hi : Integrable M)
    (hb : ∀ i x, -(part (e i) (b.probeWeight p χ) x * J i x) ≤ M x) :
    (∫ x, b.probeWeight p χ x * p x) ≤ Fintype.card ι * ∫ x, M x := by
  have h := b.probe_c1 hp hc
  have hk := b.probe_compact (p := p) hc
  have he' (x) : b.probeWeight p χ x * p x =
      ∑ i, b.probeWeight p χ x * part (e i) (J i) x := by
    rw [← Finset.mul_sum,← he x]
  simp_rw [he']
  rw [integral_finsetSum _ (fun i _ => compact_prod h.continuous hk
    (part_smooth (hJ i) (e i)).continuous)]
  refine le_trans (Finset.sum_le_sum (g := fun _ => ∫ x, M x) ?_) (by simp)
  intro i _
  rw [b.probe_ibp hp hc (hJ i),← integral_neg]
  exact integral_mono (compact_prod ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hk.fderiv_apply ℝ (e i)) (hJ i).continuous).neg hi (hb i)

theorem probe_scalar (c d p j r : ℝ) :
    -((c^2*(j-r) + 2*c*d*p)*j) ≤ (c*r - 2*d*p)^2 / 4 := by
  linarith only [sq_nonneg (2*c*j - (c*r-2*d*p))]

end BPS.Blocks
