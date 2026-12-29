# Extremal process of the zero-average Gaussian free field for d ≥ 3

Lean 4 formalization of [Sayan Das and Rajat Subhra Hazra, arXiv:1808.03500v1](https://arxiv.org/abs/1808.03500v1). The numbering follows the [arXiv PDF](https://arxiv.org/pdf/1808.03500v1).

**Status** — Lean checks the statements and several proof steps. The two principal limits remain open. The declarations `Theorem22` and `Corollary23` are definitions of type `Prop`. A full proof will construct a term of each type. The project uses no `sorry` or project-specific axioms.

## Start here

| Paper | Lean declaration | Meaning |
|---|---|---|
| [Theorem 2.2](https://arxiv.org/pdf/1808.03500v1#page=3) | [`Theorem22`](ZeroAverageGFF/Main.lean#L42) | The laws of the extremal processes converge weakly on the space of point measures with the vague topology. The limit is Poisson with intensity dt ⊗ e⁻ᶻ dz. |
| [Corollary 2.3](https://arxiv.org/pdf/1808.03500v1#page=4) | [`Corollary23`](ZeroAverageGFF/Main.lean#L53) | At every real z, the probability that all field values are at most `a_N z + b_N` tends to exp(−exp(−z)), with the constants evaluated at N = nᵈ. |
| Lemma 3.1 | [`Lemma31`](ZeroAverageGFF/Comparison.lean) | A coupling makes the two processes on the cube close in probability in a metric inducing vague convergence. |
| Lemma 4.1 | [`Lemma41`](ZeroAverageGFF/Coupling.lean) | The two boundary failure probabilities and the interior discrepancy probability vanish. |

## Proof dependencies

Open [the interactive graph](docs/dependencies.html) locally to inspect the statements, the checked reductions and links to the relevant paper pages. The graph is also available as [SVG](docs/dependencies.svg) and [Graphviz DOT](docs/dependencies.dot).

![Proof dependencies from the Green estimates through the Gumbel limit](docs/dependencies.svg)

Arrows point from inputs to conclusions. The graph follows the mathematical argument in §§2–4. Its edges are curated, with adjacent proof steps grouped for readability. The script checks for cycles and resolves declaration names against the Lean files. The exact hypotheses of every checked implication appear in the Lean declarations.

- **Cited input** means a result from the literature that still needs a Lean proof or an existing library theorem.
- **Open step** marks an outstanding argument.
- **Open result · reduction checked** means Lean has verified an implication from explicit premises. The result still needs proofs of those premises.
- **Proved step** marks a checked lemma with its stated mathematical hypotheses.

### What Lean checks

[Reductions.lean](ZeroAverageGFF/Reductions.lean) assembles the three estimates into Lemma 4.1 and connects the coupling, test comparison and vague criterion to Lemma 3.1. It also derives Theorem 2.2 conditionally on the existence of the lattice law, equation (5), Lemma 3.1, the Slutsky step and the projection of the Poisson law.

[Projection.lean](ZeroAverageGFF/Projection.lean) proves that the projection preserves compact support under pullback, acts correctly on the finite configurations, and transfers weak convergence by the continuous mapping theorem. Identifying the projected Poisson law is a separate open step.

[Maxima.lean](ZeroAverageGFF/Maxima.lean) proves the upper-tail intensity and the Poisson void formula. For positive scale, no mark strictly above z is equivalent to the maximum bound in (4). The checked reduction to Corollary 2.3 still requires Theorem 2.2, eventual positivity of the scale and the continuity-set argument for void probabilities.

## Mathematical conventions

- [Model.lean](ZeroAverageGFF/Model.lean) indexes side lengths by positive integers. The torus is `Fin d → ZMod n`. Representatives in the lattice box use the least nonnegative residues. The transition operator averages the 2d oriented steps. Poissonizing the walk gives the continuous-time kernel in (1). The lattice Green value at the origin enters both constants in (3).
- Field laws live on their coordinate spaces and satisfy Mathlib's joint Gaussian predicate with zero means and the prescribed second moments. Both limits quantify over any family of torus laws satisfying Definition 2.1. Constructing these laws is recorded separately as `TorusExistence`. The proof via (5) also needs `LatticeExistence`.
- [PointMeasures.lean](ZeroAverageGFF/PointMeasures.lean) uses locally finite countable sums of Dirac measures with multiplicity. The topology is induced by integration against compactly supported continuous real functions. The heights are `WithTop ℝ`, including +∞. The height intensity is the pushforward of e⁻ᶻ dz under the inclusion of finite heights. Joint counts on disjoint finite-intensity Borel sets specify the Poisson law.
- [GreenEstimates.lean](ZeroAverageGFF/GreenEstimates.lean) states Lemmas 2.4 and 2.7 for distinct sites. Their negative powers of distance are singular at zero, and §4.1 uses them off the diagonal. The diagonal is treated in (17) and (18).
- Lean gives total meanings to division, series and integrals. The value of the scale at n = 1 does not affect the limit. Summability of the lattice Green series, integrability of the centered heat kernel and positivity of the limiting variance still require justification in the proof development.

## Reproduce

Use [elan](https://lean-lang.org/install/) with the included Lean 4.37.1 toolchain and pinned Mathlib manifest. In the project directory run

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The audit prints the types of the principal statements, the assumptions of their reductions, and the axioms used. The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.

To update the graph after changing a declaration, run the following command with Python 3.9+ and Graphviz installed.

```sh
python3 scripts/graph.py
```

Edit the dependency table in [scripts/graph.py](scripts/graph.py) when a proof changes. Its output includes the Lean source excerpts in a self-contained viewer. The paper links require internet access.
