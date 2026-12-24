module

public import BPS.Bochner
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Smooth convex approximation in the compact-open C¹ topology. -/

public section
open Real MeasureTheory Set
open Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology
namespace BPS.SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f g V : E → ℝ}


@[expose] noncomputable def moll (k : ContDiffBump (0 : E)) (V : E → ℝ) :=
  k.normed volume ⋆[lsmul ℝ ℝ, volume] V

variable (k : ContDiffBump (0 : E))

theorem moll_smooth (h : Continuous V) : ContDiff ℝ ∞ (moll k V) :=
  k.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) k.contDiff_normed
    h.locallyIntegrable

theorem moll_convex (h : Continuous V) (hc : ConvexOn ℝ univ V) :
    ConvexOn ℝ univ (moll k V) := by
  let F := fun x y => k.normed volume y * V (x-y)
  have hi (x) : Integrable (F x) := by
    apply (show Continuous (F x) from k.continuous_normed.mul
      (h.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (k.hasCompactSupport_normed (μ := volume)).isCompact
    intro y hy
    apply subset_closure
    intro hy'
    exact hy (by simp [F,show k.normed volume y = 0 from hy'])
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  change (∫ z, F (a • x + b • y) z) ≤ a * (∫ z, F x z) + b * (∫ z, F y z)
  rw [← integral_const_mul,← integral_const_mul,← integral_add ((hi x).const_mul a) ((hi y).const_mul b)]
  apply integral_mono (hi _) (((hi x).const_mul a).add ((hi y).const_mul b))
  intro z
  have he : a • (x-z) + b • (y-z) = a • x + b • y - z := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  have hv := hc.2 (mem_univ (x-z)) (mem_univ (y-z)) ha hb hab
  rw [he,smul_eq_mul,smul_eq_mul] at hv
  exact (mul_le_mul_of_nonneg_left hv (k.nonneg_normed z)).trans_eq (by simp only [Pi.add_apply,F]; ring)

theorem moll_diff (h : ContDiff ℝ 1 V) :
    fderiv ℝ (moll k V) = k.normed volume ⋆[lsmul ℝ ℝ, volume] (fderiv ℝ V) := by
  let K := tsupport (k.normed volume)
  have hk : IsCompact K := k.hasCompactSupport_normed
  let F := fun x y => k.normed volume y * V (x-y)
  have he : moll k V = fun x => ∫ y in K, F x y := by
    funext x
    change (∫ y, F x y) = _
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [F,image_eq_zero_of_notMem_tsupport hy]).symm
  have hc : ContDiff ℝ 1 (Function.uncurry F) :=
    (k.contDiff_normed.comp contDiff_snd).mul (h.comp (contDiff_fst.sub contDiff_snd))
  funext x
  have hv := hasFDerivAt_integral_of_contDiffOn (μ := volume) (𝕜 := ℝ) (f := F) (x₀ := x)
    (u := univ) univ_mem hk (hk.measure_lt_top (μ := volume)).ne (Subset.refl K) hc.contDiffOn
  rw [he,hv.fderiv]
  change _ = ∫ y, k.normed volume y • fderiv ℝ V (x-y)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun y =>
    k.normed volume y • fderiv ℝ V (x-y)) (fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy])]
  apply setIntegral_congr_fun hk.measurableSet
  intro y _
  have hd := ((h.differentiable one_ne_zero (x-y)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).const_smul (k.normed volume y)
  dsimp only [F]
  erw [hd.fderiv]
  simp


variable {κ : ℕ → ContDiffBump (0 : E)}

theorem moll_limit (hκ : Tendsto (fun i => (κ i).rOut) atTop (𝓝 0)) (h : Continuous V) (x : E) :
    Tendsto (fun p : ℕ × E => moll (κ p.1) V p.2) (atTop ×ˢ 𝓝 x) (𝓝 (V x)) :=
  ContDiffBump.convolution_tendsto_right (φ := fun p : ℕ × E => κ p.1)
    (g := fun _ => V) (μ := volume) (hκ.comp tendsto_fst)
    (Eventually.of_forall fun _ => h.aestronglyMeasurable)
    ((h.tendsto x).comp tendsto_snd) tendsto_snd

theorem moll_diff_limit (hκ : Tendsto (fun i => (κ i).rOut) atTop (𝓝 0))
    (h : ContDiff ℝ 1 V) (x : E) :
    Tendsto (fun p : ℕ × E => fderiv ℝ (moll (κ p.1) V) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ V x)) := by
  simp_rw [moll_diff _ h]
  have hd := h.continuous_fderiv one_ne_zero
  exact ContDiffBump.convolution_tendsto_right (φ := fun p : ℕ × E => κ p.1)
    (g := fun _ => fderiv ℝ V) (μ := volume) (hκ.comp tendsto_fst)
    (Eventually.of_forall fun _ => hd.aestronglyMeasurable)
    ((hd.tendsto x).comp tendsto_snd) tendsto_snd

end BPS.SecondOrder
