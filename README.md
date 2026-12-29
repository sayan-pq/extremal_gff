# Extremal process of the zero-average Gaussian free field for d ≥ 3

[![Build and verify](https://github.com/sayan-pq/extremal_gff/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/sayan-pq/extremal_gff/actions/workflows/build.yml)
[![Comparators](https://github.com/sayan-pq/extremal_gff/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/sayan-pq/extremal_gff/actions/workflows/comparators.yml)

Lean 4 formalization of [Sayan Das and Rajat Subhra Hazra, arXiv:1808.03500v1](https://arxiv.org/abs/1808.03500v1). The numbering follows the [arXiv PDF](https://arxiv.org/pdf/1808.03500v1).

**Status** — Lean proves Theorem 2.2, Corollary 2.3, Lemmas 2.4–2.8, Lemma 3.1, Lemma 4.1, and the cited lattice Poisson limit in equation (5). The formalization uses standard Mathlib and Lean’s standard axioms.

## Verified results

| Paper | Lean declaration | Meaning |
|---|---|---|
| [Theorem 2.2](https://arxiv.org/pdf/1808.03500v1#page=3) | [`theorem_2_2`](ZeroAverageGFF/PaperReduction.lean) | The laws of the extremal processes converge weakly on the space of point measures with the vague topology. The limit is Poisson with intensity dt ⊗ e⁻ᶻ dz. |
| [Corollary 2.3](https://arxiv.org/pdf/1808.03500v1#page=4) | [`corollary_2_3`](ZeroAverageGFF/PaperReduction.lean) | At every real z, the probability that all field values are at most `a_N z + b_N` tends to exp(−exp(−z)), with the constants evaluated at N = nᵈ. |
| Lemma 3.1 | [`lemma_3_1`](ZeroAverageGFF/PaperReduction.lean) | A coupling makes the two processes on the cube close in probability in a metric inducing vague convergence. |
| Lemma 4.1 | [`lemma_4_1`](ZeroAverageGFF/PaperReduction.lean) | The two boundary failure probabilities and the interior discrepancy probability vanish. |

## Proof dependencies

Open [the interactive graph](docs/dependencies.html) locally to inspect the statements, the checked reductions and links to the relevant paper pages. The graph is also available as [SVG](docs/dependencies.svg) and [Graphviz DOT](docs/dependencies.dot).

![Proof dependencies from the Green estimates through the Gumbel limit](docs/dependencies.svg)

Arrows point from inputs to conclusions. The graph follows the mathematical argument in §§2–4. Its edges are curated, with adjacent proof steps grouped for readability. The script checks for cycles and resolves declaration names against the Lean files. The exact hypotheses of every checked implication appear in the Lean declarations.

**Proved step** marks a checked result with its stated mathematical hypotheses.

### What Lean checks

[BoundaryVarianceRate.lean](ZeroAverageGFF/BoundaryVarianceRate.lean) completes Lemma 2.8 by applying the Green estimates at Abächerli’s balanced cutoff, then using the Gaussian tail and union bound for the coupled residual fields.

[PaperReduction.lean](ZeroAverageGFF/PaperReduction.lean) combines the proof of equation (5) with the paper’s reductions to yield both main results. The proof uses the test-function comparison, Slutsky’s theorem, projection of the Poisson law, and continuity of the void event.


## Mathematical conventions

- [Model.lean](ZeroAverageGFF/Model.lean) indexes side lengths by positive integers. The torus is `Fin d → ZMod n`. Representatives in the lattice box use the least nonnegative residues. The transition operator averages the 2d oriented steps. Poissonizing the walk gives the continuous-time kernel in (1). The lattice Green value at the origin enters both constants in (3).
- Field laws live on their coordinate spaces and satisfy Mathlib's joint Gaussian predicate with zero means and the prescribed second moments. Both limits quantify over any family of torus laws satisfying Definition 2.1. The Gaussian constructions establish `TorusExistence` and `LatticeExistence`.
- [PointMeasures.lean](ZeroAverageGFF/PointMeasures.lean) uses locally finite countable sums of Dirac measures with multiplicity. The topology is induced by integration against compactly supported continuous real functions. The heights are `WithTop ℝ`, including +∞. The height intensity is the pushforward of e⁻ᶻ dz under the inclusion of finite heights. Joint counts on disjoint finite-intensity Borel sets specify the Poisson law.
- [GreenEstimates.lean](ZeroAverageGFF/GreenEstimates.lean) states Lemmas 2.4 and 2.7 for distinct sites. Their negative powers of distance are singular at zero, and §4.1 uses them off the diagonal. The diagonal is treated in (17) and (18).
- Lean gives total meanings to division, series and integrals. The value of the scale at n = 1 does not affect the limit. The development proves summability of the lattice Green series, integrability of the centered heat kernel in dimensions at least three, and positivity of the limiting variance.

## Build and verification

Install [Elan](https://lean-lang.org/install/), then run from the repository root.

```sh
lake exe cache get
lake build
lake env lean Verification/Audit.lean
```

The project pins Lean and Mathlib to v4.37.1. The audit inspects compiled project declarations for proof placeholders and unexpected axioms. For a broader report on intermediate results, run `lake env lean scripts/Audit.lean`.

## Automated verification

Both workflows run on pushes to `main`, pull requests targeting `main`, and manual dispatch.

- **Build and verify** builds the proof modules and runs the declaration audit.
- **Comparators** checks the types of Theorem 2.2 and Corollary 2.3 against the frozen definitions in [Verification/Challenge.lean](Verification/Challenge.lean). The reference shares the Gaussian-field and point-measure types and the vague topology. Lean checks definitional equality and verifies that each proof depends only on `propext`, `Classical.choice`, and `Quot.sound`.

To run the comparator locally after fetching the Mathlib cache:

```sh
lake build ZeroAverageGFF Verification.Challenge
lake env lean Verification/Compare.lean
```

## Regenerate the dependency graph

With Python 3.9+ and Graphviz installed, run `python3 scripts/graph.py`. The curated dependency table lives in [scripts/graph.py](scripts/graph.py).
