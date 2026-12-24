# Proof map

This map follows the 47-page manuscript of Qixuan Sun,
*High-Accuracy Sampling by Smoothing and Terminal Rejection*.
Names omit the prefix `BPS.`. Older results are grouped at the end.

## Theorem 2.1: accuracy and expected query cost

Proposition 4.1(a) and Appendix B give the position estimate (4.4).
Part (b) uses a centered test to control acceptance and the output law.
Proposition 4.2 and Appendix C.1 bound the cost of one trajectory.
For the difference between the paper's Poisson solution and the compact
tests used in Lean, see [second-order estimates](#second-order-estimates-on-compact-tests).

The entry point [Blocks.sample](../BPS/Theorem21.lean) constructs the finite-horizon
event chain of Algorithm 1 and the independent sequence of retries. The
query bound for one trial, [Blocks.one_trial](../BPS/Theorem21.lean), is
independent of invariance and convergence estimates.
[PerimeterData](../BPS/PerimeterBound.lean) and the proposal Poincaré
inequality are the analytic hypotheses. The proof constructs the phase
core, controls the two unbounded forms and proves the mass estimate for
general convex domains, including hard boundaries. The separate
`Blocks.sample_of_mass` also accepts direct mass certificates.

The default entry takes $M_\eta=2\sqrt e(1+M_0)-1$.
[Blocks.sample_with_bound](../BPS/Theorem21.lean) also permits the smaller
certified bound via [Reading.ProposalBound](../BPS/Reading.lean).
It uses that bound in (4.3), including zero, while retaining the target bound
$M_0$ for the cost. The default branch derives the proposal bound from
the target bound. The stronger output estimate is $\min(\varepsilon,1/2)$.

The target density is zero off the effective domain S. On S it is
$A(x,0)=\exp[-f(Kx)-Q(x)-h(x)]$. The proposal density is
$U(x)=\exp[-V_\eta(x)]$, with the common additive shift omitted. In the
Lean code `b.V` is this unshifted proposal potential; `b.W` subtracts
its infimum. This differs from the paper's use of U for the potential.
The event tested in each record uses the function `b.accept`, proved
equal to $A(x,0)/U(x)$. A successful record is the first success in a
countable product of single-trajectory records and independent uniforms. Under its hypotheses the theorem proves:

- Almost sure termination of a trial, almost sure acceptance and event-wise TV error at most $\varepsilon$.
- $\mathbb E N < 9.2$ and $\mathbb E Q_{\rm total}=\mathbb E Q_1\,\mathbb E N$,
  without independence between the cost and the outcome of a trial.
- Expected queries at most
  $9.2\cdot11(1+192\cdot11)d\sqrt{\beta/a}[1+\log((1+M_0)/\varepsilon)]$.
  The factors are loose proof constants, not simulation parameters.

### Proof and hypotheses

| Paper | Checked steps |
| --- | --- |
| §§2–3, Appendix A.1 | [Moreau](../BPS/Moreau.lean), [Blocks](../BPS/Blocks.lean): use the minimizing comparison on the effective domain to prove a supporting plane and a quadratic remainder, then differentiability, convexity and gradient Lipschitz continuity. The oracle for $g=Q+h$ uses the shifted argument and precision $B-\alpha'$ with $B=\max(4P^2,2\alpha')$. This includes zero curvature and an omitted constant first block. |
| §3, Appendix A.2 | [Slices](../BPS/Slices.lean), [Measurable](../BPS/Measurable.lean), [Finite](../BPS/Finite.lean): define density slices by a supremum including zero, identify the target, prove measurability by countable compact projections and integrability by contraction toward an interior ball. Prove pointwise and integrated ellipsoid sandwiches. |
| Lemma 3.1, Appendix A.2 | [Interpolation](../BPS/Interpolation.lean), [PrekopaLimit](../BPS/PrekopaLimit.lean), [PerimeterGrowth](../BPS/PerimeterGrowth.lean): log concavity, first-order mass upper bound including the wall, and control of all secants. [Shell](../BPS/Shell.lean) proves the layer integral and the $2\sqrt e$ bound. |
| Props. E.1 and 4.1 | [Weighted](../BPS/Weighted.lean), [Warm](../BPS/Warm.lean), [Transition](../BPS/Transition.lean), [Endpoint](../BPS/Endpoint.lean): normalize the densities, transfer the warm start, prove endpoint absolute continuity and square integrability by conditional expectation, and control both complementary event tests. |
| Appendix B.2, (4.2)–(4.3) | [Parity](../BPS/Parity.lean), [Core](../BPS/Core.lean), [Horizon](../BPS/Horizon.lean): combine the three core forms, pass the dissipation inequality through graph approximation, integrate on domain trajectories, then take endpoint energy limits for a general start. Only the approximating trajectories must be differentiable. The horizon includes $T=0$. |
| Appendix C.1 | [Minimum](../BPS/Minimum.lean), [Gap](../BPS/Gap.lean): prove attainment and the second position moment. The translation argument proves $a\le\beta$: test the translated density with $1+at(\langle e,x\rangle-c)$ and use Poincaré on $e\cdot x$ to get $1+at^2\le e^{\beta t^2}$. Take the right derivative in $t^2$. |
| §4.2 | [Moments](../BPS/Moments.lean), [BlockMoments](../BPS/BlockMoments.lean): prove the exponential moment, L² contraction through a stationary pair, endpoint integrability, and the signed slope bound from the actual block gradient. |
| Alternatives to §3 | [Growth](../BPS/Growth.lean), [Shell](../BPS/Shell.lean): alternatively bound the expanded mass directly for a globally Lipschitz residual or a quantitative inscribed ball. Both routes feed the same radial integration and constants. |
| Algorithm 1 | [Gaussian](../BPS/Gaussian.lean), [Draw](../BPS/Draw.lean), [Tape](../BPS/Tape.lean): initialize from $\rho_0\otimes\gamma_d$, use one independent product of exponential clocks, a uniform and a new Gaussian per potential event. Prove measurability and independence from the state before that event. |
| Algorithm 1 | [Hazard](../BPS/Hazard.lean), [Waiting](../BPS/Waiting.lean), [Contest](../BPS/Contest.lean), [Thinning](../BPS/Thinning.lean), [Mix](../BPS/Mix.lean), [StepLaw](../BPS/StepLaw.lean): invert the delayed clock, derive restricted densities from survival, integrate the competing clocks and the thinning mark. This includes zero velocity, zero upper rate, zero horizon, the terminal atom and the tie convention. |
| Prop. 4.2, Appendix C.1 | [Race](../BPS/Race.lean), [Reset](../BPS/Reset.lean), [Leg](../BPS/Leg.lean), [Run](../BPS/Run.lean), [Stopping](../BPS/Stopping.lean), [Events](../BPS/Events.lean): combine the signed slope and reset corrector on one leg, rule out infinitely many events and bound the expected count. See the derivation below. |
| §4.1 | [Stationary](../BPS/Stationary.lean): form the two-position law from the initial coordinate and the actual simulated endpoint. Reweight only the initial coordinate by the RN derivative. [Invariant](../BPS/Invariant.lean) supplies the invariant phase law; [Theorem21](../BPS/Theorem21.lean) takes its position marginal. |
| Algorithm 1 | [Stream](../BPS/Stream.lean), [Restart](../BPS/Restart.lean), [Sampling](../BPS/Sampling.lean): take the terminal uniform and the countable product of retries. Sum first-success probabilities and costs. |

### Query accounting (§§2 and 4)

[Oracle](../BPS/Oracle.lean) defines a program with six allowed calls:
$K$, $K^T$, two proximal maps and two block values. The interpreter records
every call and argument. A value of `none` from the second block means
$+\infty$; no separate domain oracle is used. The known quadratic is
subtracted at the proximal point. `gradient_queries` and `terminal_queries`
identify the computed gradient and weight with `b.G` and `b.accept`.

[Cached](../BPS/Cached.lean) stores the gradient at the current anchor.
`loggedAt_correct` proves equality with `atStep` at every finite step,
validity of the active cache, and the length of the log. A refresh, bounce
or rejected proposal updates the cache once. A censored step adds no
calls. [transcript_correct](../BPS/Theorem21.lean) identifies the logged
endpoint and weight at the first frozen record. The one-trial cost in
(2.4) is the length of this transcript, including the test. For positive
$L_f$ the gradient/test call counts are 4 and 7; for $L_f=0$ they are
1 and 3. The algorithm does not bill for supplied starts or arithmetic.

### The one-trial proof (Proposition 4.2 and Appendix C.1)

Let $B=\sqrt{\beta d}$, $A=20B$, $K=11\beta/\gamma$, and
$C=A\gamma+71\beta d$. At a reset, write $n$ for the number of
events already charged and $h$ for the remaining time. The score is

$$
A n+\gamma W(x)+C h+\langle v,G(x)\rangle+K\|v\|^2 .
$$

It dominates $An$ by convex smoothness. During a leg of age $u$, bound
the slope above by its affine envelope and add $A\mathcal R_{\beta\|v\|^2}(u)$.
The correction vanishes at resets. Reflection gives the negative quadratic
term in the rate, and refreshment cancels the signed drift of $\gamma W$.
The bounds $A\lambda-2\lambda^2\le 50B^2$ and
$A\sqrt{2\beta/\pi}\|v\|\le10\beta(\|v\|^2+d)$ give the one-leg inequality.
Integrating against the survival function includes the no-event atom at $h$.

The expected score cannot increase with the step index. Fatou's lemma
bounds the integral of its lower limit by the initial expectation. On a
path that never stops, $n$ increases at each step, which would force this
lower limit to infinity. Hence the path stops almost surely. With $N_T$
the final event count, the same argument gives

$$
20B\,\mathbb E N_T \le \gamma\mathbb E W(X_0)+CT+Kd .
$$

Only the **initial** energy is needed. The scalar $T_0=\max(T,T_*)$
satisfies $\gamma T_0\ge2$ and bounds the right-hand side by
$(40+171+6)B^2T_0$. Thus $\mathbb E N_T\le11BT_0$. The transcript length is at most
$7+4(\mathbf 1_{\{T>0\}}+N_T)$ block calls, giving the bound
$11(1+11BT_0)$. The chain stops at $T$; there is no additional trajectory
to $T_0$. The step in [Leg](../BPS/Leg.lean) includes the no-event
term in (C.3). [Stopping](../BPS/Stopping.lean) proves termination before
[Run.events](../BPS/Events.lean) applies the stopped estimate (4.5).
The scaled estimate (4.6) uses the block potential. For other upper
rates see Proposition 5.2 below. The [Counting](../BPS/Counting.lean) and
[Ledger](../BPS/Ledger.lean) interfaces are not hypotheses of the entry point.

### Invariance of the stopped tape

Write $\mu=\pi_\eta\otimes\gamma_d$, $z=(x,v)$ and $q(z)=\gamma+\lambda(x,-v)$.
For $f\ge 0$, let $D_t f$ denote free flight weighted by the probability of
neither a refresh nor a true bounce. Let $J$ sum the Gaussian refresh
and reflection operators weighted by their rates. Define

$$
W_0=0,\qquad W_{n+1}(t)=D_t f+\int_0^t D_u J W_n(t-u)\,du.
$$

The depth $n$ counts true events. Algorithm 1 also resets the proposal
clock after *rejections*. [Survival](../BPS/Survival.lean) differentiates
the product of envelope survival up to $u$ and true survival from $u$ to
$t$. Integrating this derivative gives the direct path plus the contribution
of the first rejected proposal. [Time](../BPS/Time.lean) and
[Renewal](../BPS/Renewal.lean) extend the identity to the source integral
by slicing the time triangle. [Branch](../BPS/Branch.lean) evaluates one
actual packet of random marks and bounds its expected $W_n$ by $W_{n+1}$.
The algorithm still pays for every rejected proposal.

Translation along a flight and [Reversal](../BPS/Reversal.lean) give
$\mu D_t f+\int_0^t\mu(q D_u f)\,du=\mu f$.
Gaussian reflection gives $\mu Jg=\mu(qg)$. Applying both identities to
the renewal expansion yields, with $L_n=\int_0^T\mu(q W_n(t))\,dt$,

$$
\mu W_{n+1}(T)+L_{n+1}=\mu f+L_n.
$$

For an indicator $f$, $L_0=0$ and the identity gives $L_n<\infty$ by
induction. Monotonicity gives $L_n\le L_{n+1}$, hence $\mu W_{n+1}(T)\le\mu f$.
See [FlightMass](../BPS/FlightMass.lean) and [SeriesMass](../BPS/SeriesMass.lean).
[Invariant](../BPS/Invariant.lean) iterates the packet bound on the
independent tape. Almost sure termination and Fatou's lemma give domination
of the returned law by $\mu$. Since both are probability measures, the
laws agree. This proof does not invoke a generator, full path reversal,
or a bound on the number of steps. It is not a proof of semigroup duality.

### The phase density and the Poisson term

[Flow](../BPS/Flow.lean) lifts functions by composition with a measure-preserving
map. The adjoint is a contraction and pushes the centered density forward,
as checked against every measurable set. [PhaseFlow](../BPS/PhaseFlow.lean)
lifts the initial position density error to the stationary tape and pushes it
to the simulated phase endpoint. Its projection onto position functions
equals the centered density of the warm-start output. At zero time, the
lift is velocity independent, and its squared norm is the initial $\chi^2$.
This constructs a family of contractions; no semigroup law is used here.

[GradientSpace](../BPS/GradientSpace.lean) pairs centered continuously differentiable
$f$ with $Jf=v\cdot\nabla f$. The Gaussian second moment and the weighted
Poincaré inequality give $\sqrt a\|f\|\le\|Jf\|$.
[Elliptic](../BPS/Elliptic.lean) extends $Jf\mapsto\sqrt a\,f$ continuously
to the closure of the gradients. Its adjoint applied to $g$ is the weak
scaled Poisson gradient $w$, with $\langle w,Jf\rangle=\sqrt a\langle g,f\rangle$
and $\|w\|\le\|g\|$. Orthogonal projection onto the same space is contractive.
[Orbit](../BPS/Orbit.lean) evaluates the parity energy at physical time
$t/\sqrt a$ using these quantities. A general energy trace uses no Hessian
or bounce-form terms. These still occur on the differentiable core.

[Continuity](../BPS/Continuity.lean) proves that, almost surely, both
first clocks leave a positive interval of free flight. [Strong](../BPS/Strong.lean)
uses dominated convergence on bounded continuous functions and density in
$L^2$ to obtain strong continuity at zero. [Averages](../BPS/Averages.lean)
constructs the time average by pushing forward along the random readout
at $\delta u$, $u\in(0,1]$. Its pairing with every test is the integral
of the pairings, and the average tends to the initial density in $L^2$.
The auxiliary uniform variable is only used in this proof.

[EnergyLimit](../BPS/EnergyLimit.lean) propagates the averaged start to
each fixed observation time. The energy is continuous, so both approximation
limits follow. [GraphLimit](../BPS/GraphLimit.lean) proves the energy is
continuously differentiable, splits its derivative into the three actual
Fréchet derivatives, and passes to limits of phase densities and their
derivatives. It supplies the gap and projection estimates on each core pair.

### From the simulator to the weak generator

The suffix independence of the random tape holds at packet boundaries.
A deterministic time cut may instead fall inside a flight, so it cannot
simply be treated as a fresh packet. [Cut](../BPS/Cut.lean) splits true
survival and the renewal integral at the cut. For the increasing limit
$K_t$ of the renewal series this gives $K_{s+t}f\le K_s K_t f$ for
nonnegative $f$. [Conditional](../BPS/Conditional.lean) conditions on the
initial phase and repeats the finite-step comparison and Fatou argument.
The conditional expectation of the actual simulated readout is dominated
by $K_t f$. Invariance and the mass bound make this an equality almost
everywhere for integrable $f$. The same mass argument gives equality at the
cut. [Composition](../BPS/Composition.lean) tests first against indicators,
then uses adjunction to obtain the semigroup law on all of phase $L^2$.

Write $g_0$ for the centered start and $s=t/\sqrt a$. By strong continuity,
[Semigroup](../BPS/Semigroup.lean) rewrites the propagated average and
differentiates the two moving endpoints in $L^2$:

$$
x(t)=\frac1\delta\int_s^{s+\delta}P_u^*g_0\,du,\qquad
v(t)=x'(t)=\frac{P_{s+\delta}^*g_0-P_s^*g_0}{\sqrt a\,\delta}.
$$

Here $t,\delta>0$. The physical-time right derivative of $P_h^*x(t)$ at
$h=0$ is $\sqrt a\,v(t)$. The phase mean of $x(t)$ is zero.

[Barrier](../BPS/Barrier.lean) bounds the backward increment for a bounded
test $\varphi$ with bounded continuous generator $\mathcal L\varphi$.
Let $C$ bound $|\mathcal L\varphi|$, $S_u$ denote true survival and
$F_u$ denote free flight. Induction on renewal depth, after shifting the
test by a constant, gives

$$
P_h\varphi(z)-\varphi(z)
\le Ch+\int_0^h S_u(z)\big(\mathcal L\varphi(F_u z)-C\big)\,du.
$$

The bound is at most $Ch$ and has right derivative $\mathcal L\varphi(z)$
at zero. Applying it to both signs controls the difference quotients
without a uniform bound on the jump rate after a Gaussian refresh.
[Backward](../BPS/Backward.lean) uses an arbitrary sequence tending to zero
from the right, so the exceptional sets can be combined countably.
Dominated convergence gives the strong backward derivative.
[Generator](../BPS/Generator.lean) verifies the test hypotheses for every
compactly supported $C^1$ function, including at zero gradient where the
rate vanishes. Thus `Initial.weak_generator` proves

$$
\sqrt a\int v(t)\varphi\,d\mu=\int x(t)\mathcal L\varphi\,d\mu,
\qquad
\mathcal L\varphi=v_{\rm vel}\cdot\nabla_x\varphi+
\gamma(\Pi\varphi-\varphi)+\lambda(\varphi\circ R-\varphi).
$$

[PhaseCoreWeak](../BPS/PhaseCoreWeak.lean) cuts off this weak equation,
retaining the refresh correction. On compact sets the weighted graph
transfers to Lebesgue measure in position times the standard Gaussian in
velocity. [PhaseCoreDomain](../BPS/PhaseCoreDomain.lean) uses the
measure-preserving free flight group to integrate two weak derivatives
by parts; taking the double orthogonal complement gives graph density.
[PhaseCoreClosure](../BPS/PhaseCoreClosure.lean) transfers the graph back.
Subtracting a fixed smooth corrector times the residual mean gives
centered compact smooth approximants converging together with their
generator images. This is `Initial.smooth_phase`.

### Second-order estimates on compact tests

Appendix B.2 uses the spatial Bochner identity (B.5) and completes
squares in (B.6). Lean obtains the same contraction bound. The difference is how the proof reaches the Poisson term.
The paper uses local $H^2$ regularity to approximate a solution of $Lu=p$
in the graph norm of $L$. Lean constructs the
[weak Poisson gradient](#the-phase-density-and-the-poisson-term) directly.
It applies the second-order estimates to smooth compactly supported tests,
then [passes the mixed terms to the limit](#closing-the-energy-estimate).

[SecondOrder](../BPS/SecondOrder.lean) commutes mixed partials and integrates
twice by parts. For a smooth compactly supported $f$, summing the crossed
terms gives $\int\|\nabla^2 f\|_{\rm F}^2=\int(\Delta f)^2$ in an
orthonormal basis. Write $V$ for the potential and
$L f=\nabla V\cdot\nabla f-\Delta f$. For smooth $V$,
[SecondOrder.Test.bochner](../BPS/Bochner.lean) uses the weighted adjoint
$D_i^*=(D_i V)-D_i$ to prove the full integrated identity

$$
\int (Lf)^2 e^{-V}\,dx
=\int \bigl(\|\nabla^2 f\|_{\rm F}^2
+\langle\nabla f,\nabla^2 V\,\nabla f\rangle\bigr)e^{-V}\,dx.
$$

For a convex $C^1$ potential, [Mollifier](../BPS/Mollifier.lean) smooths
$V$ by convolution while preserving convexity. At each smooth approximation
the curvature term is nonnegative, so we drop it **before** taking the limit.
Only the potential and its first derivative then need to converge uniformly
on the support of $f$. [SecondOrder.Test.convex_bound](../BPS/BochnerLimit.lean)
passes this inequality to the limit, and
[Blocks.compact_bochner](../BPS/PositionBound.lean) normalizes the weight
for the actual proposal:

$$
\int\|\nabla^2 f\|_{\rm F}^2\,d\pi_\eta\le\int (Lf)^2\,d\pi_\eta.
$$

[SpeedMoments](../BPS/SpeedMoments.lean) obtains the third absolute and
fourth moments $\sqrt{8/\pi}$ and $3$ from the gamma integral.
[Wick](../BPS/Wick.lean) polarizes the fourth moment, obtaining the exact
variance $2\|H\|_{\rm F}^2$ of a symmetric Gaussian quadratic form.
[TraceBound](../BPS/TraceBound.lean) controls $H-(\operatorname{tr}H)ee^\top$
by Cauchy–Schwarz against $I-ee^\top$ and allows $e=0$.
[TransportBound](../BPS/TransportBound.lean) combines these estimates for
$H=\nabla^2 f$ and $e$ the normalized gradient of the proposal potential,
or zero at a critical point. With $Q_x$ the centered Gaussian quadratic
form of $H-(\nabla V\cdot\nabla f)ee^\top$, the checked estimate is

$$
\int\|Q_x\|_{L^2(\gamma_d)}^2\,d\pi_\eta(x)
\le 2(1+\sqrt d)^2\int (Lf)^2\,d\pi_\eta.
$$


### Closing the energy estimate

For $w$ orthogonal to the range of $I+L$ on smooth compact tests,
[PositionGraph](../BPS/PositionGraph.lean) convolves the distributional
equation for $Uw$. Testing it against a growing cutoff times the mollified
density and the reciprocal weight gives the estimate in
[PositionError](../BPS/PositionError.lean). The cutoff gradient and the
Lipschitz commutator vanish jointly. Fatou's lemma gives $Uw=0$.
[PositionRange](../BPS/PositionRange.lean) deduces density of this range.

If instead $w$ annihilates $L$, choose $u_n+Lu_n\to w$. Green's identity
gives $\|Lu_n\|\le\|u_n+Lu_n-w\|$. The weak Poisson equation then
makes every centered $p$ orthogonal to $w$. Thus the range of $L$ is
dense in the centered space. For a compact smooth test $f$, Gaussian
covariance and integration by parts give
$\mathrm{poisson}(Lf)=\sqrt a\,Jf$ (`Blocks.poisson_compact`).
By continuity of the Poisson map,
[Blocks.poisson_sequence](../BPS/PoissonSequence.lean) thus obtains both
limits from a single sequence of compact smooth tests:

$$
Lu_n\to p\quad\text{in }L^2(\pi_\eta),\qquad
\sqrt a\,Ju_n\to\mathrm{poisson}(p)\quad\text{in }L^2(\mu).
$$

[BounceLimit](../BPS/BounceLimit.lean) passes the square-root jump bound
through a subsequence using reflection invariance and Fatou's lemma.
[TransportFlight](../BPS/TransportFlight.lean) identifies the signed
flight term and [TransportLimit](../BPS/TransportLimit.lean) passes its
pairing with the even residual to the limit. Only this scalar pairing
and a norm bound enter the mixed form; no strong convergence of the
unbounded transport operator is asserted.
[CoreForms](../BPS/CoreForms.lean) combines the three Fréchet derivative
identities. [SmoothForms](../BPS/SmoothForms.lean) proves the two estimates
and the identities on each centered graph point. Finally
[RealizedPairs](../BPS/RealizedPairs.lean) constructs `Initial.pairs` for
the simulated process. This closes the graph-limit argument used by
[Theorem21](../BPS/Theorem21.lean).

### Perimeter and the mass ratio

For $Z(t)=\int A(x,t)\,dx$, [PrekopaLine](../BPS/PrekopaLine.lean),
[PrekopaProduct](../BPS/PrekopaProduct.lean) and
[PrekopaLimit](../BPS/PrekopaLimit.lean) prove the integral inequality
used to make $\log Z$ concave. To control every secant from zero,
it suffices to bound the growth at arbitrarily short positive times.

- [PerimeterAway](../BPS/PerimeterAway.lean) bounds the first-order
  increment off the wall using the interior gradient. The tail is
  controlled by dilation toward an interior ball and then vanishes
  by dominated convergence.
- [PerimeterProjection](../BPS/PerimeterProjection.lean) bounds the
  volume of an orthogonal projection by the Euclidean surface measure
  fixed in [Surface](../BPS/Surface.lean). Directional sweeping, a trace
  limit and the layer-cake formula give the local upper bound in
  [PerimeterPatch](../BPS/PerimeterPatch.lean).
- [PerimeterGauge](../BPS/PerimeterGauge.lean) uses differentiability of a
  convex gauge and local radial charts to obtain sharp cones almost
  everywhere on the wall. [PerimeterJoin](../BPS/PerimeterJoin.lean)
  assembles compact patches with null overlaps in the weighted wall
  measure. The exceptional compact set has zero charge; a coarser cone
  there suffices.

[PerimeterBound](../BPS/PerimeterBound.lean) removes the cutoff and
lets the cone parameter decrease to one. This yields
$Z(t)\le Z(0)\exp(t\sqrt{\eta_g}\,P)$ in
[PerimeterGrowth](../BPS/PerimeterGrowth.lean). The proof needs an upper
bound only. The alternative two-sided variation argument in
[Proposal](../BPS/Proposal.lean) takes local collar data; it is not on
the dependency path of the main theorem.

### Assumptions at the entry point

- [Blocks](../BPS/Blocks.lean) specifies the convex blocks, quadratic
  split, linear map, positive scale bound and proximal minimization
  oracles. [PerimeterData](../BPS/PerimeterBound.lean) states closedness
  of the epigraph, positive mass, a lower bound on the potential, and
  finiteness and the stated bound on the two weighted perimeter terms.
  Positive real integral in Lean entails integrability. Explicit
  integrability of the two perimeter terms prevents the zero default
  for a divergent integral. A minimum, as assumed in the paper, supplies
  the lower bound.
- [Poincare](../BPS/Gap.lean) only tests continuously differentiable
  functions with square-integrable value and gradient. The stated
  $H^1$ assumption covers these tests. The warm start is expressed
  through absolute continuity, integrability of the likelihood ratio
  under the initial law, and its expectation minus one. The remaining
  parameters are $d=\dim E\ge1$, $a>0$, $M_0\ge0$ and $0<\varepsilon<1$.
- The [direct estimates](../BPS/Growth.lean) are optional alternatives
  for `sample_of_mass`. They use a full-domain Lipschitz residual or a
  quantitative inscribed ball. The main theorem does not require either.

## Lower bound and analytic reductions

### Theorem 5.1: orthant obstruction (Appendix D)

[Orthant.smooth_barrier](../BPS/OrthantBarrier.lean) takes the Euclidean
gradient via its line derivatives and squared Lipschitz inequality, finite
density integral, domination on the orthant, positive precisions and
nonzero dimension. It derives the descent inequality without convexity.
[OrthantMass](../BPS/OrthantMass.lean) and [OrthantScale](../BPS/OrthantScale.lean)
integrate the coordinate comparisons. The result includes both mass bounds,
their exact inversions and a quadratic lower bound at any fixed budget
$C>1$. [gain_gt](../BPS/OrthantConstant.lean) certifies $c>0.582$ by
integrating a polynomial minorant. [sharp](../BPS/OrthantSharp.lean)
checks the piecewise quadratic equality example for $\beta\ge\alpha$,
including derivatives at zero, the Lipschitz estimate and the integral.

### Proposition 5.2: cost of thinning (Appendix C.2)

The Lean identifiers retain the label E.7 from the earlier manuscript.
This result concerns measurable upper rates, not the earlier denoising corollary.

The count theorem is [Blocks.Gate.propositionE7_all](../BPS/GateE7.lean).
The event-law theorem is [Blocks.Gate.cylinder_law](../BPS/GateHistory.lean).
Both allow $\gamma=0$. The former uses the library's smooth block
potential, a normalized proposal of positive mass, positive dimension and
an absolutely continuous initial position with square-integrable density
ratio. The initial velocity is independent standard Gaussian. No gap or
mixing bound is required for counting. This is a block-potential
specialization, not a new interface for all smooth potentials.

1. [Gate.ofRate](../BPS/MeasurableGate.lean) takes a jointly measurable
   upper rate and the two inequalities on nonnegative ages. It derives
   local integrability by domination and sets the rate to zero at negative
   ages. [RateIntegral](../BPS/RateIntegral.lean) proves the integration
   formula for its absolutely continuous survival function. Neither the
   rate nor its age derivative needs to be continuous.
2. [Gate.marked, splice, peel](../BPS/Gate.lean) split a candidate with
   an independent uniform into a bounce and a null event. Each branch of
   [Gate.jump](../BPS/GateStep.lean) resets the anchor. The censored atom
   pays at the horizon. [Gate.erase](../BPS/GateErase.lean) sums over
   arbitrarily many intervening rejections with a geometric remainder
   bound on each fixed flight.
3. [Gate.cylinder_law](../BPS/GateHistory.lean) compares the erased
   recursion with the direct true-event resolvent for any finite list
   of measurable tests of event type, time remaining and outgoing phase,
   followed by censoring and a bounded terminal test. This describes
   exactly the specified number of genuine events. There is no separate
   construction on a topological space of càdlàg paths.
4. [Gate.trial](../BPS/GateLaw.lean) is the joint law of phase and total
   event count. [Gate.normalized, mean_events](../BPS/GateMass.lean)
   derive nonexplosion and the tail-sum identity. The rejection mean
   is the supremum of the expected rejected charges stopped at event $n$.
   [Gate.first_reject](../BPS/GateCharge.lean) integrates the reset
   correction. [Gate.reward_bound](../BPS/GateOccupation.lean) turns it
   into a time integral, yielding (5.3). Adding true bounces, refreshes
   and one initial gradient gives the charge in (5.4) for positive time.
   Lean charges an initial gradient even at zero time. There is no
   additional charge to evaluate the supplied clock. The trace estimate
   (5.5) for general potentials is outside this statement.
5. For positive refresh, [Gate.propositionE7](../BPS/PropositionE7.lean)
   identifies the phase marginal with the original tape. For zero refresh,
   [GateDirect](../BPS/GateDirect.lean) and [GateZero](../BPS/GateZero.lean)
   compare the true series with the no-refresh branch of the unit-rate
   series for finiteness only. Conservation of speed gives the sharp
   rejection allowance without a comparison factor.

### Proposition E.1: independent rejection and warm starts

[Rejection.accepted](../BPS/Rejection.lean) bounds the change in each
event probability after weighting and normalization. [Trials.sharp](../BPS/Trials.lean)
keeps the lower bound on acceptance and sums the retry series to give
$1/\hat p\le C/(1-C\delta)\le 2C$ for $\delta\le 1/(2C)$.
[Transfer.renyi_two](../BPS/Transfer.lean) proves the second-moment
comparison in density coordinates. It assumes the supplied density and
integrability conditions. These reductions do not cover the entire family
of Rényi orders, the external samplers in Table 1 or the numerical protocols.

## Earlier results (65-page manuscript, 2026-12-22)

The numbers in this section belong to the earlier manuscript.
A **reduction** takes additional hypotheses that must be verified before applying it.

### Corollary 5.2: Crossing TR-BPS (p. 16, proof in Appendix G)

[Denoise.Path.corollary52](../BPS/Corollary52.lean) takes a
[Path](../BPS/PathModel.lean) specification of the block oracles for
(5.3), orthonormal pixel and edge bases, and $0<\varepsilon<1$.
The model fixes $d=n+1\ge16$, the signal in the unit cube, the forward
difference, the scaled TV penalty, the orthant and the scale parameters.
The statement quantifies over implementations of those oracles.
The initial law is the normalized restricted Gaussian density
`law volume (tilt b 0)`. Sampling this density in coordinates and the
scalar cost of sorting are outside the block query model.

1. [PathGeometry](../BPS/PathGeometry.lean) derives the mass bound at
   $P=3d$ from the unit ball centered at the all-ones vector. This
   bypasses the face-by-face perimeter estimate in Appendix G.
   [PathWarm](../BPS/PathWarm.lean) uses midpoint interpolation to prove
   $Z_+ Z_- \le e^4 Z_0^2$ and the initial chi-square bound.
2. [UnitBochner](../BPS/UnitBochner.lean), [UnitLimit](../BPS/UnitLimit.lean)
   and [UnitCompact](../BPS/UnitCompact.lean) separate the unit quadratic,
   smooth the convex remainder and pass the strong curvature estimate
   to the limit. [UnitDense](../BPS/UnitDense.lean) proves density on
   the mean-zero subspace; [Blocks.unit_gap](../BPS/UnitGap.lean) proves
   the needed Poincaré inequality with constant one.
3. [Path.cross_bound](../BPS/CrossClock.lean) identifies the actual wall
   gradient and bounds the excess by $4\|v\|^2t$ independently of
   $k=36d^2$. [CrossPieces](../BPS/CrossPieces.lean) gives at most $d$
   distinct positive cuts, the positive-part affine formula on each
   gap and the integrated-hazard inversion test. Zero speed is separate.
4. [PathMarginal](../BPS/PathMarginal.lean), [PathFisher](../BPS/PathFisher.lean)
   and [Path.fisher](../BPS/Structured.lean) prove directly that
   $\int\|G\|^2\,d\pi_\eta\le 5d+36d^2\sum_i\Pr(X_i\le0)\le113d^2$.
   The Gaussian positive-part identity and [Initial.mean_rate](../BPS/TapeRate.lean)
   give the rate estimate used in (E.28).
5. [Path.draw and calls](../BPS/CrossTrial.lean) use the actual crossing
   kernel, charging the initial gradient when $T>0$, one gradient per
   event and a terminal test. [Path.output](../BPS/Corollary52.lean)
   applies E.7 and the positive-refresh tape identity before independent
   retries. The final theorem proves almost sure acceptance, event-wise
   TV error at most $\varepsilon$, mean trial count below $9.2$, and
   expected total block queries at most
   $9.2[11+3840(7+\sqrt{2\sqrt{e}\,e^4\cdot113/2})]d\sqrt d(1+\log(1/\varepsilon))$.
   No separate trial-law, accounting, warm-start, mass or gap certificate
   is a hypothesis of the final theorem.

### Proposition F.2: Gaussian lower bounds (reduction)

[RadialStart](../BPS/RadialStart.lean) constructs the law with twice the
mass below a given half-mass threshold. It proves normalization,
$\chi^2=1$, initial CDF $\min(2D,1)$, monotonicity of the radius-squared
mean under domination, the squared weight integral, the power-exponential
maximum and the small-ball-to-first-moment estimate.
[RadialLower](../BPS/RadialLower.lean) derives the scaled time and
true-bounce inequalities from the quantile test, flux, dissipation,
moment, domination and compensation hypotheses.

**Outstanding:** identify the Gaussian radial and velocity distributions
and their constants $A_{d,\rm rad}$ and $k_d$, derive those process
identities and bounds for every refresh rate from the Gaussian BPS,
and justify the asymptotic constants. The displayed finite-time lower
bounds are conditional on these inputs.

### Other reading-edition statements

| Paper | What the current results cover | Missing for the full extension |
| --- | --- | --- |
| A.2–A.4 | Block smoothing, rejection and warm transfer for the main theorem; [Transfer](../BPS/Transfer.lean) on density and acceptance tests. | All smooth-block branches and the overlap-to-gap comparison. |
| B.1–B.5 | Proximal comparison, upper mass growth and radial integration above; [Variation](../BPS/Variation.lean) on collar hypotheses, [Kink](../BPS/Kink.lean) on the scalar penalty. | Full first-variation equality for the stated epigraph class and product-law bias asymptotics. |
| Appendix C | [Growth](../BPS/Growth.lean) on inscribed balls and Lipschitz residuals, [Pilot](../BPS/Pilot.lean) on first success and the cap. | General gap certificates, the complete perimeter alternatives and statistical pilot guarantees. |
| E.1–E.6, §§F.1–F.4 | The block simulator and centered horizon used above; [Rates](../BPS/Rates.lean), [Energy](../BPS/Energy.lean) and [Centered](../BPS/Centered.lean) for selected estimates. | All abstract-potential and strong-convexity variants, optimized leading coefficient and asymptotics. |
| G, H | Wall increments and structured accounting above, [Scales](../BPS/Scales.lean) for parameter and perturbation bounds. | Full known-boundary model, external sampler theorems and their initialization costs. |

## Earlier certificate: the longer horizon (43-page draft)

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

### Inputs and proof steps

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

### Other results in the historical draft and their limits

These are separate results; their presence does not mean they are all
used by the main certificate.

| Draft | Module | What is checked |
| --- | --- | --- |
| A.3, 4.1 | [Trials](../BPS/Trials.lean) | The sharp reciprocal bound $C/(1-C\delta)$ and the centered bound below $9.2$. The latter takes the centered change of measure for $p$ and the squared position error budget as inputs. The count and cost series are summed, without constructing an independent sequence. |
| E.1(b), G.1, I.1(b,c) | [Geometry](../BPS/Geometry.lean) | Cancellation for opposite signs; speed, sign reversal and involution for the reflection; the convex pullback in the sublevel ball and the supporting-plane distance. These are inner product space results; no first variation, divergence theorem or process law is assumed proved by the diagrams. |
| B.1 | [Prox](../BPS/Prox.lean) | Completing the square in a real inner product space, equivalence of objective comparisons on a set, and a Lipschitz gap bound. A minimizer still needs membership and existence. |
| B.1, B.4, I.1–2 | [Reduction](../BPS/Reduction.lean) | Scalar inequalities for smoothing parameters, an inradius, and a pilot threshold. |
| B.2–4 | [Mass](../BPS/Mass.lean) | A tangent estimate from log-concavity and a right derivative, the zero-curvature case and an explicit Gaussian bound. |
| C.1, G.2–3 | [Energy](../BPS/Energy.lean) | Scalar spectral multipliers, coefficients, quadratic bounds and a time choice. |
| C.1–2, G.4–6 | [Rates](../BPS/Rates.lean) | Scalar dissipation, parameter optimization and curvature bounds. |
| C.4, G.8 | [Centered](../BPS/Centered.lean) | Second moments, signed test estimate and acceptance margin. The reading edition uses the centered variance in §4.1; the minimum of both variance bounds in the appendix is separate. |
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

## Scope beyond Theorem 2.1

The older certificate still takes the radial comparison and dissipation form as hypotheses.
The library does not verify the external samplers, functional inequality
transfers, isoperimetric comparisons or empirical findings in the draft.

For the exact list of theorem names, see [theorems.txt](theorems.txt).
