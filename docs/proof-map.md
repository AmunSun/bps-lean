# Proof map

References are to the 43-page working draft of *High-Accuracy Sampling by
Smoothing and Terminal Rejection*. Equation numbers may change. The Lean
statements, including all hypotheses, are the precise specification.
Names below omit the namespace prefix `BPS.`.

## What the main theorem proves

[Certificate.sample](../BPS/Certificate.lean) is a conditional version of
Theorem 2.1 using the time choice in (C.6). Write $\mu$ for the ideal
position proposal, $\nu$ for the terminal position law, and $p$ for the
measurable acceptance function with values in $[0,1]$. For a measurable
event $E$, define

$$
P = \int p\,d\nu, \qquad
R_\lambda(E) = \frac{\int_E p\,d\lambda}{\int p\,d\lambda}.
$$

For $0 < \varepsilon \le 1/2$, the theorem gives

$$
P > 0, \qquad P^{-1}\le 4 e^\Delta, \qquad
|R_\mu(E)-R_\nu(E)|\le\varepsilon.
$$

It also sums the geometric series and bounds its value:

$$
\sum_{n=0}^\infty (1-P)^n N
= \frac{N}{P}
\le 4e^\Delta c(1+GJ)\,d\sqrt{\beta/a}\,L.
$$

Interpreting this series as an expected total cost requires independent
restarts with mean cost $N$ per reached trial. The theorem proves a
`HasSum` statement over real numbers. It does not construct the sequence
of trials. Interpreting $R_\mu$ as a particular target $\pi$ requires
$\int_E p\,d\mu=\pi(E)\int p\,d\mu$ on all measurable events.

## Inputs and proof steps

1. **Mass and acceptance.** The inputs `hf`, `hs` and `ha` give
   $U \le e^\Delta S$, the radial mass comparison (B.7) for $S/Z$,
   and $\int p\,d\mu=Z/U$. Here $Z$, $S$ and $U$ are the target,
   residual-only smoothed and fully smoothed masses. Given
   $0\le b\le 1/2$, [Mass.acceptance](../BPS/Mass.lean) bounds the
   ideal acceptance probability below by $1/(2e^\Delta)$.
2. **Decay.** The energy $H$ is continuous on the nonnegative half-line
   and differentiable at positive times. The hypothesis `hform` supplies
   the scalar bound from (G.5). [Rates.dissipation](../BPS/Rates.lean)
   makes its quadratic form nonnegative.
   [Decay.parity](../BPS/Decay.lean) integrates the resulting differential
   inequality. The initial and final comparisons `hinit`, `hend` connect
   the energy at times $0$ and $\sqrt a\,T$ to the density error.
3. **Terminal rejection.** The input `hdens` gives the event identity for
   the terminal density $1+\psi$ relative to $\mu$. Under the horizon
   bound `htime`, [Output.one_draw](../BPS/Output.lean) turns the
   integrated squared error into an event bound, then applies
   [Rejection.accepted](../BPS/Rejection.lean). The event convention
   for TV is $\sup_E |\mu(E)-\nu(E)|$.
4. **Cost.** The inputs include $N\le c(1+T_0\Gamma)$,
   $\Gamma\le J\sqrt{\beta d}$ and $T\le T_0\le G\sqrt{d/a}\,L$.
   [Cost.queries](../BPS/Cost.lean) uses the covering horizon $T_0$;
   accuracy is evaluated at $T$, which may be zero. Uniform bounds
   on $G,J,c$ and the choice of $L$ must be supplied to infer a
   complexity statement for a concrete sampler.

## Other results and their limits

These are separate results; their presence does not mean they are all
used by the main certificate.

| Draft | Module | What is checked |
| --- | --- | --- |
| B.1 | [Prox](../BPS/Prox.lean) | Completing the square in a real inner product space, equivalence of objective comparisons on a set, and a Lipschitz gap bound. A minimizer still needs membership and existence. |
| B.1, B.4, I.1–2 | [Reduction](../BPS/Reduction.lean) | Scalar inequalities for smoothing parameters, an inradius, and a pilot threshold. |
| B.2–4 | [Mass](../BPS/Mass.lean) | A tangent estimate from log-concavity and a right derivative, the zero-curvature case and an explicit Gaussian bound. |
| C.1, G.2–3 | [Energy](../BPS/Energy.lean) | Scalar spectral multipliers, coefficients, quadratic bounds and a time choice. |
| C.1–2, G.4–6 | [Rates](../BPS/Rates.lean) | Scalar dissipation, parameter optimization and curvature bounds. |
| C.4, G.8 | [Centered](../BPS/Centered.lean) | Second moments, signed test estimate and acceptance margin. The alternative time choice (C.13) is not assembled into a certificate. |
| §4, C.5, G.9 | [Envelope](../BPS/Envelope.lean) | Positive parts, wall increments and algebra of the drift inequality. |
| (C.9), J.3 | [Clock](../BPS/Clock.lean) | Inversion for positive slope and a thinning identity, without constructing a Poisson clock. |
| §5, G.10 | [Cost](../BPS/Cost.lean) | Finite sums over coordinates, envelope excess, a numerical bound for dimension at least 16, and cost conversions. |
| D.2 | [Transfer](../BPS/Transfer.lean) | A log second-moment inequality in density coordinates, and a target event bound given an external sampler's TV guarantee and the weighted measure identity. |
| §3.2, E.1(b) | [Orthant](../BPS/Orthant.lean) | A pointwise sign-sum bound for lists under midpoint and domination hypotheses, and a quadratic bound given a mass budget. The integral comparison is separate. |
| F.1 | [Kink](../BPS/Kink.lean) | One-dimensional identities, overlap and rescaling steps; no asymptotic equivalence. |
| G.6, G.8 | [Radial](../BPS/Radial.lean) | Scalar reductions for radial tests, bounce counts and centered weights. |
| H.1 | [Scales](../BPS/Scales.lean) | Budget allocation, optimality within two smoothing bounds, perturbation estimates and shifted weights. |
| I.1–2 | [Pilot](../BPS/Pilot.lean) | First success on a simultaneous good event, a geometric tail estimate and a counterexample to constraining the center to be nonnegative. |
| J.4 | [Observations](../BPS/Observations.lean) | Identities for ratios, rotations and segment integrals. |

## Remaining analytic work

Connecting the certificate to the full process still requires the
weighted first variation and layer integration behind (B.7); a construction
of the Markov process, its generator, semigroup, core and domain estimates
leading to (G.5); and the compensator, trace and entropy estimates for cost.
The library does not verify the external samplers, functional inequality
transfers, isoperimetric comparisons or empirical findings in the draft.

For the exact list of theorem names, see [theorems.txt](theorems.txt).
