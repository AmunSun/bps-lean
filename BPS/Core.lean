module

public import BPS.Parity

/-! §E.4: extend a quadratic-form inequality in the graph norm, then
integrate on domain trajectories and pass to the L² limit. -/

public section
open Filter Real Set
open scoped Topology RealInnerProductSpace
namespace BPS.Parity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Values of the three directional derivatives on a centered core:
half the squared L² norm, the mixed transport term, and half the squared
Poisson-gradient norm. γ is in dimensionless time. -/
structure Forms (s : State H) (γ n cross w : ℝ) : Prop where
  norm : n = -γ*(‖s.even‖^2+‖s.odd‖^2) - ‖s.bounce‖^2
  mixed : cross = -s.z^2 + ⟪s.even,s.transport⟫ + ⟪s.proj,s.odd⟫ -
    γ*⟪s.w,s.odd⟫ - ⟪s.bounce,s.test⟫
  poisson : w = ⟪s.w,s.odd⟫

theorem Forms.eval {s : State H} {y r n c w : ℝ} (h : Forms s (y+r) n c w) :
    n + 2*r*c + 2*r^2*w = -loss r y s := by
  rw [h.norm,h.mixed,h.poisson,loss]
  ring

/-- Approximate each domain pair (ψ,Gψ) by core pairs. Only convergence
of observable forms is required. Bounds for unbounded individual pieces
need not pass to the limit. -/
structure Graph (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d E D : ℝ) where
  core : ℕ → State H
  n : ℕ → ℝ
  c : ℕ → ℝ
  w : ℕ → ℝ
  estimates : ∀ i, Bounds (core i) (transport d) (bounce d)
  forms : ∀ i, Forms (core i) (transport d + rate d) (n i) (c i) (w i)
  value : Tendsto (fun i => energy (rate d) (core i).toTrace) atTop (𝓝 E)
  derivative : Tendsto (fun i => n i + 2*rate d*c i + 2*rate d^2*w i) atTop (𝓝 D)

theorem Graph.bound {d E D : ℝ} (g : Graph (H := H) d E D) (hd : 1 ≤ d) :
    D + 2*rate d * E ≤ 0 := by
  obtain ⟨hr,_,hy,hfeas⟩ := parameters hd
  apply le_of_tendsto (g.derivative.add (g.value.const_mul (2*rate d)))
  refine Eventually.of_forall fun i => ?_
  rw [(g.forms i).eval]
  linarith only [dissipation hr hy hfeas (g.estimates i)]

/-- Domain trajectories indexed by i. Approximation of a general L²
start is required only at the initial and the observation times. -/
structure Approximation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (d T : ℝ) (s : ℝ → Trace H) where
  E : ℕ → ℝ → ℝ
  D : ℕ → ℝ → ℝ
  continuous : ∀ i, ContinuousOn (E i) (Ici 0)
  deriv : ∀ i t, 0 < t → HasDerivAt (E i) (D i t) t
  graph : ∀ i t, 0 < t → Graph H d (E i t) (D i t)
  start : Tendsto (fun i => E i 0) atTop (𝓝 (energy (rate d) (s 0)))
  finish : Tendsto (fun i => E i T) atTop (𝓝 (energy (rate d) (s T)))

theorem Approximation.decay {d T : ℝ} {s : ℝ → Trace H}
    (h : Approximation H d T s) (hd : 1 ≤ d) (ht : 0 ≤ T) :
    energy (rate d) (s T) ≤ energy (rate d) (s 0) * exp (-(2*rate d*T)) := by
  apply le_of_tendsto_of_tendsto h.finish (h.start.mul_const _)
  exact Eventually.of_forall fun i => Decay.dissipation_to_decay ht
    (h.continuous i) (h.deriv i) (fun t ht' => (h.graph i t ht').bound hd)

theorem approximate_budget {d M V ξ : ℝ} (hd : 1 ≤ d) (hm : 0 ≤ M) (hv : 0 ≤ V)
    (hx : 0 < ξ) (s : ℝ → Trace H)
    (hbound : ∀ t, 0 ≤ t → ‖(s t).w‖ ≤ (s t).z)
    (he : (s 0).even = 0) (ho : (s 0).odd = 0) (hz : (s 0).z^2 ≤ M)
    (h : Approximation H d (horizon d M V ξ) s) :
    (s (horizon d M V ξ)).z^2 * V ≤ ξ^2 := by
  let T := horizon d M V ξ
  have hT : 0 ≤ T := div_nonneg (le_max_left _ _) (parameters hd).1.le
  have hi := initial (r := rate d) (hbound 0 le_rfl) he ho hz
  have hl := lower (parameters hd).1 (hbound T hT)
  apply at_horizon hd hm hv hx
  linarith only [hl,h.decay hd hT,mul_le_mul_of_nonneg_right hi (exp_pos (-(2*rate d*T))).le]

end BPS.Parity
