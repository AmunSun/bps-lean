module

public import BPS.PositionRange

/-! Approximate centered data and their Poisson gradients simultaneously. -/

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

variable [IsProbabilityMeasure (law volume b.U)] {a : ℝ}

omit [CompleteSpace D] [IsProbabilityMeasure (law volume b.U)] in
theorem vel_cov (u v : E) :
    (∫ w, ⟪u,w⟫ * ⟪v,w⟫ ∂stdGaussian E) = ⟪u,v⟫ := by
  have hi (t : E) : Integrable (fun w => ⟪t,w⟫ ^ 2) (stdGaussian E) := by
    by_cases ht : t = 0
    · simp [ht]
    exact Integrable.of_integral_ne_zero ((velocity_square t).trans_ne (by positivity))
  have he (w : E) : ⟪u,w⟫ * ⟪v,w⟫ = ((⟪u+v,w⟫^2 - ⟪u-v,w⟫^2)/4) := by
    rw [inner_add_left,inner_sub_left]
    ring
  simp_rw [he]
  rw [integral_div,integral_sub (hi _) (hi _),velocity_square,velocity_square,
    norm_add_sq_real,norm_sub_sq_real]
  ring

omit [CompleteSpace D] in
theorem vel_pair {r s : b.VelL} {F G : E → E}
    (hr : ⇑r =ᵐ[b.phaseLaw] fun z => ⟪F z.1,z.2⟫)
    (hs : ⇑s =ᵐ[b.phaseLaw] fun z => ⟪G z.1,z.2⟫) :
    ⟪r,s⟫ = ∫ x, ⟪F x,G x⟫ ∂law volume b.U := by
  have hi : Integrable (fun z => ⟪F z.1,z.2⟫ * ⟪G z.1,z.2⟫) b.phaseLaw := ((Lp.memLp r).ae_eq hr).integrable_mul ((Lp.memLp s).ae_eq hs)
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) ((integral_prod _ hi).trans ?_)
  · filter_upwards [hr,hs] with z h₁ h₂
    rw [Real.inner_apply,h₁,h₂]
  exact integral_congr_ae (ae_of_all _ fun x => vel_cov (F x) (G x))

omit [CompleteSpace D] [IsProbabilityMeasure (law volume b.U)] in
theorem pos_inner {p q : b.PosL} (hp : ⇑p =ᵐ[law volume b.U] f)
    (hq : ⇑q =ᵐ[law volume b.U] k) :
    ⟪p,q⟫ = ∫ x, f x * k x ∂law volume b.U := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp,hq] with x h₁ h₂
  rw [Real.inner_apply,h₁,h₂]

omit [CompleteSpace D] in
theorem test_centered (hf : SecondOrder.Test f) {j : b.VelL}
    (hj : ⇑j =ᵐ[b.phaseLaw] veloc f) :
    ∃ u : b.testPairs, u.val.2 = j ∧
      ⇑u.val.1 =ᵐ[law volume b.U] fun x => f x - (∫ y, f y ∂law volume b.U) := by
  let c := ∫ y, f y ∂law volume b.U
  have hi := b.pos_test_mem hf
  have hu : MemLp (fun x => f x - c) 2 (law volume b.U) := hi.sub (memLp_const c)
  have hp : (hu.toLp _,j) ∈ b.testPairs := by
    refine ⟨?_,fun x => f x-c,gradient f,hf.smooth.of_le (by simp) |>.sub contDiff_const,
      fun x => ?_,hu.coeFn_toLp,?_⟩
    · change (∫ x, hu.toLp _ x ∂law volume b.U) = 0
      rw [integral_congr_ae hu.coeFn_toLp,integral_sub (hi.integrable (by norm_num))
        (integrable_const _)]
      simp [c]
    · exact (hf.smooth.differentiable (by simp) x).hasGradientAt.hasFDerivAt.sub_const c
    exact hj.trans (ae_of_all _ fun z => by simp only [inner_gradient_left]; rfl)
  exact ⟨⟨_,hp⟩,rfl,hu.coeFn_toLp⟩

theorem poisson_compact (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (hf : SecondOrder.Test f) {l : b.PosL} {j : b.VelL}
    (hl : ⇑l =ᵐ[law volume b.U] b.positionL e f)
    (hj : ⇑j =ᵐ[b.phaseLaw] veloc f) : b.poisson a l = √a • j := by
  obtain ⟨hm,hw⟩ := b.poisson_weak ha hpi hz l
  obtain ⟨p,hp,_⟩ := b.test_centered hf hj
  have hm' : j ∈ LinearMap.range b.derivMap := ⟨p,hp⟩
  have ho : b.poisson a l - √a • j ∈ (LinearMap.range b.derivMap)ᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨q,rfl⟩
    change ⟪b.poisson a l - √a • j,q.val.2⟫ = 0
    obtain ⟨_,g,G,hg,hG,he,hj'⟩ := q.property
    have hj₁ : ⇑j =ᵐ[b.phaseLaw] fun z => ⟪gradient f z.1,z.2⟫ :=
      hj.trans (ae_of_all _ fun z => by simp only [inner_gradient_left]; rfl)
    rw [inner_sub_left,hw,real_inner_smul_left,b.pos_inner hl he,b.vel_pair hj₁ hj',
      b.green_compact e hf hg hz]
    simp_rw [fun x => (hG x).gradient,sub_self]
  have hd := b.Grad.sub_mem hm (b.Grad.smul_mem (√a) ((LinearMap.range b.derivMap).le_topologicalClosure hm'))
  rw [show b.Grad = _ from (LinearMap.range b.derivMap).orthogonal_orthogonal_eq_closure.symm] at hd
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hd _ ho))

theorem poisson_pair (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    (hf : SecondOrder.Test f) {p l u : b.PosL} (hp : (∫ x, p x ∂law volume b.U) = 0)
    (hl : ⇑l =ᵐ[law volume b.U] b.positionL e f)
    (hu : ⇑u =ᵐ[law volume b.U] f) :
    ⟪b.poisson a p,b.poisson a l⟫ = a * ⟪p,u⟫ := by
  have hj := b.compact_veloc_mem hf hz
  obtain ⟨v,hv,hc⟩ := b.test_centered hf hj.coeFn_toLp
  have he : ⟪p,v.val.1⟫ = ⟪p,u⟫ := by
    rw [b.pos_inner (EventuallyEq.rfl (f := ⇑p)) hc,b.pos_inner (EventuallyEq.rfl (f := ⇑p)) hu]
    simp_rw [mul_sub]
    have hi : Integrable (fun x => p x * f x) (law volume b.U) := (Lp.memLp p).integrable_mul (b.pos_test_mem hf)
    rw [integral_sub hi
      (((Lp.memLp p).integrable (by norm_num)).mul_const _),integral_mul_const,hp,zero_mul,sub_zero]
  rw [b.poisson_compact e ha hpi hz hf hl hj.coeFn_toLp,real_inner_smul_right,← hv,
    (b.poisson_weak ha hpi hz p).2 v,he,← mul_assoc,mul_self_sqrt ha.le]

omit [IsProbabilityMeasure (law volume b.U)] in
theorem resolvent_contraction (hz : 0 < ∫ x, b.U x) {w y l : b.PosL}
    (hw : w ∈ (b.posRange e 0)ᗮ) (hf : SecondOrder.Test f)
    (hy : ⇑y =ᵐ[law volume b.U] fun x => 1 * f x + b.positionL e f x)
    (hl : ⇑l =ᵐ[law volume b.U] b.positionL e f) :
    ‖l‖ ≤ ‖y - w‖ := by
  have hm : l ∈ b.posRange e 0 := ⟨f,hf,by simpa only [zero_mul,zero_add] using hl⟩
  have he : ⇑(y-l) =ᵐ[law volume b.U] f := by
    filter_upwards [Lp.coeFn_sub y l,hy,hl] with x h k j
    simp only [h,Pi.sub_apply,k,j,one_mul,add_sub_cancel_right]
  have h : 0 ≤ ⟪l,y-l⟫ := by
    rw [b.pos_inner hl he,b.green_compact e hf (hf.smooth.of_le (by simp)) hz]
    exact integral_nonneg (fun _ => real_inner_self_nonneg)
  have hb := (le_abs_self ⟪l,y-w⟫).trans (abs_real_inner_le_norm l (y-w))
  rw [inner_sub_right,(Submodule.mem_orthogonal _ _).mp hw _ hm,sub_zero] at hb
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at h
  rcases (norm_nonneg l).eq_or_lt with h0|h0
  · exact h0 ▸ norm_nonneg _
  exact le_of_mul_le_mul_left (by nlinarith only [h,hb]) h0

theorem position_dense (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    {p : b.PosL} (hp : (∫ x, p x ∂law volume b.U) = 0) :
    p ∈ (b.posRange e 0).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro w hw
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp
    (show w ∈ closure (b.posRange e 1 : Set b.PosL) from b.resolvent_dense e hz w)
  choose u hu he using (show ∀ n, ∃ f, SecondOrder.Test f ∧
    ⇑(y n) =ᵐ[law volume b.U] fun x => 1*f x + b.positionL e f x from hy)
  let l := fun n => (b.compact_L_mem e (hu n) hz).toLp _
  have hl (n) : ⇑(l n) =ᵐ[law volume b.U] b.positionL e (u n) :=
    (b.compact_L_mem e (hu n) hz).coeFn_toLp
  have hlim : Tendsto l atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => b.resolvent_contraction e hz hw (hu n) (he n) (hl n))
    simpa using (ht.sub_const w).norm
  have ht' : Tendsto (fun n => y n - l n) atTop (𝓝 w) := by simpa using ht.sub hlim
  have h₁ : Tendsto (fun n => ⟪b.poisson a p,b.poisson a (l n)⟫) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := b.poisson a p)).inner
      (((b.poisson a).continuous.tendsto _).comp hlim)
  have h₂ := ((tendsto_const_nhds (x := p)).inner ht').const_mul a
  have heq : a * ⟪p,w⟫ = 0 := by
    apply tendsto_nhds_unique h₂
    apply h₁.congr
    intro n
    apply b.poisson_pair e ha hpi hz (hu n) hp (hl n)
    filter_upwards [Lp.coeFn_sub (y n) (l n),he n,hl n] with x h k j
    simp only [h,Pi.sub_apply,k,j,one_mul,add_sub_cancel_right]
  exact (mul_eq_zero.mp heq).resolve_left ha.ne'

theorem poisson_sequence (ha : 0 < a) (hpi : b.Poincare volume a) (hz : 0 < ∫ x, b.U x)
    {p : b.PosL} (hp : (∫ x, p x ∂law volume b.U) = 0) :
    ∃ (u : ℕ → E → ℝ) (_ : ∀ n, SecondOrder.Test (u n))
      (hL : ∀ n, MemLp (b.positionL e (u n)) 2 (law volume b.U))
      (hJ : ∀ n, MemLp (veloc (u n)) 2 b.phaseLaw),
      Tendsto (fun n => (hL n).toLp _) atTop (𝓝 p) ∧
      Tendsto (fun n => √a • (hJ n).toLp _) atTop (𝓝 (b.poisson a p)) := by
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp
    (show p ∈ closure (b.posRange e 0 : Set b.PosL) from b.position_dense e ha hpi hz hp)
  choose u hu he using (show ∀ n, ∃ f, SecondOrder.Test f ∧
    ⇑(y n) =ᵐ[law volume b.U] fun x => 0*f x + b.positionL e f x from hy)
  simp only [zero_mul,zero_add] at he
  let L := fun n => b.compact_L_mem e (hu n) hz
  let J := fun n => b.compact_veloc_mem (hu n) hz
  refine ⟨u,hu,L,J,ht.congr ?_,(((b.poisson a).continuous.tendsto p).comp ht).congr ?_⟩
  · exact fun n => Lp.ext ((he n).trans (L n).coeFn_toLp.symm)
  exact fun n =>
    b.poisson_compact e ha hpi hz (hu n) (he n) (J n).coeFn_toLp

end BPS.Blocks
