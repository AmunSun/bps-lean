# BPS: smoothing and terminal rejection in Lean 4

This library formalizes parts of *High-Accuracy Sampling by Smoothing and
Terminal Rejection*. It studies how a bound on a proposal distribution
translates into an accuracy and cost guarantee after terminal rejection.

**Scope.** The main result is conditional. The library does not construct
the continuous-time Bouncy Particle Sampler (BPS) or prove all of the
analytic estimates needed for that process. It contains proofs, not a
sampling implementation.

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
with the [inventory](docs/theorems.txt). The 116 names include auxiliary
lemmas across 20 modules. They are not a count of results in the paper.

## Read the formalization

```lean
import BPS

#check BPS.Rejection.accepted
#check BPS.Certificate.sample
#print axioms BPS.Certificate.sample
```

Start with [the statement of the certificate](BPS/Certificate.lean) and
the [proof map](docs/proof-map.md). The certificate combines a mass
comparison, an energy inequality and a bound on the cost of one trial.
Its accuracy conclusion compares **two normalized, weighted proposals**.
To interpret the ideal one as the target, one still needs the weighted
measure identity. [Transfer.through_acceptance](BPS/Transfer.lean) shows
a separate reduction with that identity as an explicit hypothesis.

## License

[Apache License 2.0](LICENSE).
