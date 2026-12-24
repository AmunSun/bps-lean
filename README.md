# TR-BPS in Lean 4

This library formalizes Theorems 2.1 and 5.1 of Qixuan Sun's
*High-Accuracy Sampling by Smoothing and Terminal Rejection*. The main
entry is [Blocks.sample](BPS/Theorem21.lean). It bounds the error of the
first accepted position and the expected number of block queries, including
all retries. [Blocks.sample_with_bound](BPS/Theorem21.lean) also accepts a smaller
certified warm bound. Costs use the length of the cached oracle transcript.

## What is verified

References follow the 47-page manuscript. See the [proof map](docs/proof-map.md)
for the hypotheses, proof dependencies and differences from the paper.
Its [elliptic estimates](docs/proof-map.md#second-order-estimates-on-compact-tests)
section explains how Lean uses the Bochner identity on compact tests to
bound the mixed terms in the paper's position contraction proof.

| Paper | Entry point (under `BPS`) | Scope |
| --- | --- | --- |
| Theorem 2.1 | [Blocks.sample](BPS/Theorem21.lean) | First accepted sample, TV accuracy and expected total queries |
| Theorem 5.1 | [Orthant.smooth_barrier](BPS/OrthantBarrier.lean) | Orthant lower bound; [sharpness](BPS/OrthantSharp.lean) |
| Proposition 5.2 | [Blocks.Gate.propositionE7_all](BPS/GateE7.lean), [cylinder_law](BPS/GateHistory.lean) | Event counts and finite histories for the library's block potentials |
| Proposition E.1 | [Trials.sharp](BPS/Trials.lean), [Transfer.renyi_two](BPS/Transfer.lean) | Rejection and retry bounds; second-moment transfer, not all Rényi orders |

The last two rows concern analytic reductions. The names `propositionE7_all`
and [Denoise.Path.corollary52](BPS/Corollary52.lean) retain older numbering.
The latter is a separate denoising result. The numerical experiments
and external sampler guarantees are outside this library.

For Theorem 2.1, the inputs are the block and proximal-oracle specifications, the target
and weighted perimeter data, a Poincaré inequality for the proposal,
a chi-square warm start, and the dimension and accuracy parameters.
[PerimeterData](BPS/PerimeterBound.lean) lists the geometric inputs.
The proof derives the mass bound and constructs the phase core from the
same random tape as the algorithm. Neither a local volume formula nor a
mixing or approximation certificate is an input. The construction is
measure-theoretic, not executable simulation code.

## A result you can use independently

Let $p$ be any measurable acceptance function taking values in $[0,1]$.
Suppose the ideal proposal accepts with probability at least $1/C$, where
$C>0$, and the actual proposal differs from it by at most $\delta$ on every
measurable event. If $\delta \le 1/(2C)$, then

- the actual acceptance probability is at least $1/(2C)$;
- after weighting each proposal by $p$ and normalizing, the two probabilities
  of any measurable event differ by at most $C\delta$.

[Rejection.accepted](BPS/Rejection.lean) proves this on an arbitrary
measurable space. The proof uses the event and its complement together.
The [worked example](examples/Acceptance.lean) specializes it to $C=4$
and $\delta=1/100$.

## Reproduce the checks

Install [elan](https://lean-lang.org/install/), Git and Python 3.9 or later.
From the repository root, run:

```sh
python3 scripts/verify.py --cache
```

On Windows use `py -3` in place of `python3`. The script uses only the Python
standard library. The first run downloads dependencies and the mathlib cache
for the modules needed here. Omit `--cache` on subsequent runs.

Lean is pinned to [4.36.0](lean-toolchain), and mathlib to
[`fc4f59e`](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
[Lake's manifest](lake-manifest.json) fixes the transitive revisions.
With dependencies available, the Lean checks can also be run directly:

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true examples/Acceptance.lean
```

[Audit.lean](scripts/Audit.lean) inspects the compiled declarations in
the imported BPS modules. It rejects axiom dependencies outside
`propext`, `Classical.choice` and `Quot.sound`, and compares the named theorems
with the [inventory](docs/theorems.txt). The 1,051 names across 209 modules include auxiliary
lemmas and instances. They are not a count of results in the paper.
The [612 generated theorem records](docs/generated.txt) are listed separately.
The audit checks the combined inventory with multiplicities and inspects
axiom dependencies for all 3,025 declarations, including definitions.

## Read the formalization

```lean
import BPS

#check BPS.Rejection.accepted
#check BPS.Trials.sharp
#check BPS.Transfer.renyi_two
#check BPS.PL.integral
#check BPS.Blocks.perimeter_geometry
#check BPS.Blocks.one_trial
#check BPS.Blocks.invariant
#check BPS.Blocks.Initial.semigroup
#check BPS.Blocks.Initial.averaged_deriv
#check BPS.Blocks.Initial.weak_generator
#check BPS.Blocks.poisson_weak
#check BPS.Blocks.compact_bochner
#check BPS.Velocity.quadratic_variance
#check BPS.Blocks.compact_transport
#check BPS.Blocks.poisson_sequence
#check BPS.Blocks.Initial.smooth_phase
#check BPS.Blocks.Initial.realized_pairs
#check BPS.Blocks.sample
#check BPS.Blocks.sample_with_bound
#check BPS.Orthant.smooth_barrier
#check BPS.Orthant.sharp
#check BPS.Denoise.Path.fisher
#check BPS.Blocks.Gate.propositionE7_all
#check BPS.Blocks.Gate.cylinder_law
#check BPS.Denoise.clock_segment
#check BPS.Denoise.Path.corollary52
#print axioms BPS.Blocks.sample
```

Start with [the block theorem](BPS/Theorem21.lean) and the
[proof map](docs/proof-map.md). The theorem compares the **first accepted
output with the target**. It derives the radial mass comparison, the
centered error and count bounds, and the expected total cost from the
inputs listed in the proof map. The [generic centered reduction](BPS/Reading.lean)
is used internally.
[Direct bounds](BPS/Growth.lean) allow the same guarantee via
`Blocks.sample_of_mass` for a globally Lipschitz residual on full space
or a quantitative inscribed ball. These are alternative proofs of mass
control, not restrictions on the perimeter theorem.

The [earlier certificate](BPS/Certificate.lean) uses a different, longer
horizon and compares two normalized weighted laws. It is retained for
backward compatibility.

## Citation and license

See [CITATION.cff](CITATION.cff) for citation metadata and
[LICENSE](LICENSE) for the Apache License 2.0.
