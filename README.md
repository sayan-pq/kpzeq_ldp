# Fractional moments of the stochastic heat equation in Lean

[![Build and verify](https://github.com/sayan-pq/kpzeq_ldp/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/sayan-pq/kpzeq_ldp/actions/workflows/build.yml)
[![Comparators](https://github.com/sayan-pq/kpzeq_ldp/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/sayan-pq/kpzeq_ldp/actions/workflows/comparators.yml)

Lean formalization of the main results of *Fractional Moments of the Stochastic
Heat Equation* by Sayan Das and Li-Cheng Tsai. Numbering follows
[arXiv version 2](https://arxiv.org/pdf/1910.09271v2).

## Verified results

All declarations below are in the `KPZLDP` namespace. Import
[KPZLDP.lean](KPZLDP.lean) to use them. The [main proofs](KPZLDP/Main.lean)
establish both parts of Theorem 1.2 and its uniform refinement without
additional hypotheses.

| Paper | Lean declaration | Result |
| --- | --- | --- |
| Theorem 1.2(a) | `theorem1_2a_checked` | For every real $p>0$, the $p$-th moment of $Z(2t,0)e^{t/12}$ has logarithmic growth rate $p^3/12$. |
| Theorem 1.2(b) | `theorem1_2b_checked` | For every $y>0$, the event $H(2t,0)+t/12\geq ty$ has logarithmic probability rate $-4y^{3/2}/3$. |
| Theorem 1.2(a)\* | `theorem1_2aStar_checked` | Decomposes the moment into a leading term and a remainder, with the uniform bounds (1.8)–(1.9). |
| Remark 1.3 | `remark1_3_checked` | Extends both limits to each fixed spatial point with the parabolic correction $x^2/(4t)$. |
| (1.5) | `strictUpperTail_checked` | Gives the same upper-tail rate for the strict threshold $H(2t,0)+t/12>ty$. |
| (1.10)–(1.11) | [`fredholmInput_checked`](KPZLDP/Crossover.lean) | Identifies the Laplace transform with the Airy Fredholm determinant for every positive time. |
| §1 | `gueLimit_checked` | The centered height divided by $t^{1/3}$ converges in distribution to the GUE Tracy–Widom law. |
| Remark 2.4 | [`remark2_4_checked`](KPZLDP/SharpCutoff.lean) | Improves the power of $t$ in the cutoff estimate (2.20) from $-5/6$ to $-1$. |

The [model](KPZLDP/Model.lean) uses the full-line stochastic heat equation
with delta initial data from [hskpz_bulk](https://github.com/sayan-pq/hskpz_bulk/tree/6d381fc4ce64cb8b6afee6690399498ccf7abdd1).
Write $Z$ for its solution and $H=\log Z$ for the Hopf–Cole height.
Both limits in [Theorem 1.2](KPZLDP/Model.lean#L69) use the natural logarithm
divided by $t$ as $t$ tends to infinity. The [refined bounds](KPZLDP/Moments.lean#L119) use one
constant for all $t\geq t_0$ and $p\geq p_0$ once the two positive lower
cutoffs are fixed.

[Rendered dependency graph](graph/dependencies.svg) · [Graphviz source](graph/dependencies.dot) · [Statement index](graph/index.md) · [Proof notes](PROOFS.md)

### Reading the graph

Each arrow points from a prerequisite to a result that uses it. The
[163 hand-curated arrows](graph/statements.tsv) follow the paper’s proof
structure. The Fredholm expansion separates the leading term in §3 from
the higher exterior powers in §4. Their bounds give the moment limit.
Markov’s inequality and exponential tilting then give the two sides of
the upper-tail limit in §5. The [smoothed asymptotic](KPZLDP/Proxy.lean)
in §1.1 follows from that limit and the exterior trace estimates.

The index covers all 94 numbered displays, (1.6-int), and supporting steps.
Of 89 frozen propositions, **80 are proved** (green), **7 are refuted**
(red) and **2 are cited** (purple). The [source discrepancies](#source-discrepancies)
below explain the seven corrections. The two background results,
[the lower-tail speed in (1.4)](KPZLDP/Model.lean#L60) and
[the Gaussian polymer comparison in Remark 1.1](KPZLDP/Discussion.lean#L24),
remain statement-only. Neither is a premise of any proof.

<details>
<summary>Mathematical conventions</summary>

- The probability space and the full-line delta-to-point solution come from [hskpz_bulk at 6d381fc](https://github.com/sayan-pq/hskpz_bulk/blob/6d381fc4ce64cb8b6afee6690399498ccf7abdd1/HalfSpaceKPZ/Probability/SHEChaos.lean#L639). At positive time `Z t x` evaluates `fullSHEKernel 0 0 t x` under `whiteNoiseLaw`. The zero extension for nonpositive arguments totalizes the real functions. The delta initial condition is a separate weak L² limit against bounded continuous tests. The mild identity and uniqueness use ordered Wiener chaos.
- The Hopf–Cole height is `log Z`. The observables are `V t = H (2*t) 0 + t/12` and `U t = Z (2*t) 0 * exp (t/12)`. Lean checks positivity, finite positive moments, the equality of their moment expressions and the parabolic spatial shift. Logarithmic limits require eventual positivity. One-sided rate bounds use eventual exponential inequalities, including for events of zero probability.
- The kernel is [airyRealLaplaceKernel](https://github.com/sayan-pq/hskpz_bulk/blob/6d381fc4ce64cb8b6afee6690399498ccf7abdd1/HalfSpaceKPZ/Polymer/ACQRealLaplace.lean#L16) at inverse temperature `t^(1/3 : ℝ)`. The signed integral Fredholm coefficients define the exterior traces after removing their alternating sign. The [basis expansion](KPZLDP/Wedge.lean) follows from two applications of Andréief's identity. The operator model uses complex L² of the nonnegative half-line, approximation numbers for singular values, and an extended nonnegative Schatten norm. Lean verifies existence, positivity after sign adjustment, trace class and the trace in every orthonormal basis.
- Derivatives on [0,1] use `iteratedDerivWithin`. The endpoint σ = ∞ in Lemma 4.1 means s = 0. Exterior powers start at L = 1 and the higher series starts at L = 2. Multi-indices take values in `Fin (n+1)` and have sum n. Throughout, n is the natural floor of p plus one, including integer p.
- Remark 1.1 uses the cited one-dimensional simple-walk Gaussian polymer as background. Remark 2.4 is interpreted as the possibility of improving the power 5/6 in (2.20). The printed cross-reference there points to (2.12), whose power is 7/6.

</details>

## Source discrepancies

**All seven discrepancies can be corrected locally without changing the main theorems or the paper’s overall proof strategy.** Lean verifies [Theorem 1.2(a), Theorem 1.2(b) and the uniform refinement 1.2(a)\*](KPZLDP/Main.lean) against the [frozen reference statements](Verification/Reference.lean), with the original hypotheses, constants, exponents and conclusions intact.

Two corrections deserve particular attention. Lemma 4.3 needs a separate bound for fixed points of a permutation. In (4.19), the product of trace factors must stay inside a single integral for Proposition 4.6 to apply. Both printed inequalities are false in general, but the corrected estimates suffice for the rest of the proof.

The [statement index](graph/index.md) links to Lean’s refutations of all seven printed formulations. The original statements remain unchanged, and the corrections have separate names.

| Printed claim | Issue | Route in the graph |
| --- | --- | --- |
| Lemma 1.4, (1.16) | For the zero variable, n = 1 and α = 0, the left side is 1 under Lean's zero-power convention and the first integral is 0. | `fractionalPositive` restricts the identity to the positive target exponents used in the paper. |
| Lemma 4.3, (4.10) | For k = 1 the projection onto two basis vectors gives 2 on the left and √2 on the right. | `fixedPointBound` uses the absolute diagonal sum for each fixed point. Longer cycles retain the Hilbert–Schmidt bound. |
| (1.15) | Taking the printed negative branch up to 1/4 and zero thereafter satisfies (1.15). At y = 1, choosing ξ = 1 gives 0, above the proposed supremum −11/12. | `variationalFamily` records the positive-rate version. This discussion is independent of the main proof. |
| (2.23) | With q = 4, t = b = 1, the exponential of the phase exceeds the proposed bound throughout [0,1). | The quadratic gap from (2.24) controls both regions. |
| (3.5)–(3.6) | At n = 0, s = 1, s′ = 2 and t = 1, the printed integral is exactly half the positive trace norm. | `integralRemainder` uses coefficient 1. |
| (4.5) | With t = 1 and σ = 0, the logistic factor makes the weighted integral strictly smaller. | The separate statement `traceSplit` uses an inequality. |
| (4.19) | The [product of integrals](KPZLDP/ProductOutside.lean) contradicts the growth of the exterior generating function at short times. | The separate statement `integratedBound` integrates the product as required by Proposition 4.6. |

## Build and verification

With [Elan](https://lean-lang.org/install/), Git, Python 3.9 or later and
Graphviz installed, run these commands from a fresh checkout.

```sh
bash scripts/setup.sh
lake build
```

The [setup script](scripts/setup.sh) checks out the pinned SHE library and
fetches the Mathlib cache. The project uses Lean `v4.37.0-rc2` and
[Mathlib at 0c200c9](https://github.com/leanprover-community/mathlib4/commit/0c200c9b54fe785fbaeea52be8f47c60245788bc).
The [Lake manifest](lake-manifest.json) pins transitive dependencies.

The full build passed locally. Lean reported only `propext`,
`Classical.choice` and `Quot.sound` for `theorem1_2_checked` and
`theorem1_2aStar_checked`.

## Automated verification

Both workflows run on pushes to `main`, pull requests targeting `main`
and manual dispatch. The badges above link to the latest runs.

- [**Build and verify**](.github/workflows/build.yml) — [Audit.lean](Verification/Audit.lean) checks compiled
  project declarations, including private lemmas, for `sorry` placeholders,
  local axioms and dependencies outside the three permitted axioms.
- [**Comparators**](.github/workflows/comparators.yml) — [Compare.lean](Verification/Compare.lean) checks
  definitional equality with the [independent statements](Verification/Reference.lean)
  of (1.6)–(1.9). Both formulations share the upstream noise, heat kernel,
  Airy and Fredholm primitives. The audit checks the unconditional proofs
  against these reference types.
- **Dependency graph** — The build workflow runs [graph.py](scripts/graph.py) to check all 14 original
  source files against the [frozen manifest](Verification/frozen.sha256)
  from [commit 9e8ef1b](https://github.com/sayan-pq/kpzeq_ldp/commit/9e8ef1b3a0130e6e2d90235754ff83b26c5e2b58).
  It verifies coverage, acyclicity, witness types and axiom dependencies
  before rendering the graph. It rejects unproved prerequisites for any
  proof or refutation.

To rerun the checks after building, use

```sh
lake env lean Verification/Audit.lean
lake env lean Verification/Compare.lean
python3 scripts/graph.py
```
