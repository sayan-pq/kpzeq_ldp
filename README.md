# Fractional moments of the Stochastic Heat Equation

Lean 4 formalization and proof dependencies for Sayan Das and Li-Cheng Tsai, [arXiv:1910.09271v2](https://arxiv.org/pdf/1910.09271v2), 7 August 2020.

**Lean verifies Theorem 1.2 and its uniform refinement 1.2(a)\*.** The [proofs](KPZLDP/Main.lean) have no remaining hypotheses. They give the positive fractional moment exponent $p^3/12$ and the upper-tail exponent $-4y^{3/2}/3$ for the full-space SHE with delta initial data. The argument uses the all-positive-time Fredholm identity, the leading and remainder estimates, and the Markov and exponential tilting bounds in §5. The strict-tail version, the fixed spatial point extension and the GUE limit also check.

- [Proof record and departures from the paper](PROOFS.md)
- [Statement index with page, equation and Lean source links](graph/index.md)
- [Full dependency graph](graph/dependencies.svg) · [DOT](graph/dependencies.dot) · [Editable statement and edge list](graph/statements.tsv)
- [Theorem 1.2](KPZLDP/Model.lean#L69) · [Refined estimate](KPZLDP/Moments.lean#L119) · [Compiled proofs](KPZLDP/Main.lean)

## Build and check

Use Git, elan, Python 3.9+ and Graphviz. From a fresh checkout run

```sh
bash scripts/setup.sh
lake build
python3 scripts/graph.py
```

The setup script checks out the pinned full-space SHE library and runs its Mathlib setup and binary cache. The project uses Lean `v4.37.0-rc2` and Mathlib [0c200c9](https://github.com/leanprover-community/mathlib4/commit/0c200c9b54fe785fbaeea52be8f47c60245788bc). Transitive Lake dependencies are pinned in [lake-manifest.json](lake-manifest.json).

The graph check compares the original 14 Lean source files byte for byte with the [frozen manifest](Verification/frozen.sha256) from commit `9e8ef1b`. The default build includes [independent reference statements](Verification/Reference.lean) and [definitional equality checks](Verification/Compare.lean) for (1.6)–(1.9). These checks share the upstream noise, heat kernel, Airy and Fredholm primitives. They compare the definitions of both statements, including the integrals for the leading and remainder terms, and check the types of the compiled proofs.

```lean
import KPZLDP
open KPZLDP

#check fredholmInput_checked
#check theorem1_2a_checked
#check theorem1_2b_checked
#print axioms theorem1_2aStar_checked
#print axioms theorem1_2_checked
```

## Reading the graph

The 89 propositions cover the numbered results, including the starred refinement, the remarks, all 94 numbered displays plus (1.6-int), and supporting steps. Some displays are definitions or intermediate calculations grouped with their mathematical use. The graph has 163 hand-curated arrows from prerequisites to results. Arrows record the mathematical route, including repairs where required. The graph checker verifies each witness in Lean. It rejects any proof or counterexample whose listed prerequisites include an unproved claim.

| Label | Meaning |
| --- | --- |
| proved | Lean checks a proof of the proposition. |
| cited | External mathematical input or background result. |
| refuted | Lean checks a counterexample to the printed formulation. |

The default build also runs [Verification.Audit](Verification/Audit.lean). It checks the main and refined conclusions against the reference types without hypotheses. It scans every compiled declaration in the imported project modules, including private helpers, for placeholders, local axioms and unapproved axiom dependencies. Run it separately with `lake env lean Verification/Audit.lean`.

The graph script checks declaration coverage, missing or duplicated edges, acyclicity, equation coverage, witness types and rendered node and edge counts. It audits the transitive axioms of the indexed propositions, their witnesses and the principal implications. The allowlist is `propext`, `Classical.choice` and `Quot.sound`. The script excludes refuted nodes as prerequisites. Proposition definitions introduce no proof assumptions into the library.

## Mathematical conventions

- The probability space and the full-line delta-to-point solution come from [hskpz_bulk at 6d381fc](https://github.com/sayan-pq/hskpz_bulk/blob/6d381fc4ce64cb8b6afee6690399498ccf7abdd1/HalfSpaceKPZ/Probability/SHEChaos.lean#L639). At positive time `Z t x` evaluates `fullSHEKernel 0 0 t x` under `whiteNoiseLaw`. The zero extension for nonpositive arguments totalizes the real functions. The delta initial condition is a separate weak L² limit against bounded continuous tests. The mild identity and uniqueness use ordered Wiener chaos.
- The Hopf–Cole height is `log Z`. The observables are `V t = H (2*t) 0 + t/12` and `U t = Z (2*t) 0 * exp (t/12)`. Lean checks positivity, finite positive moments, the equality of their moment expressions and the parabolic spatial shift. Logarithmic limits require eventual positivity. One-sided rate bounds use eventual exponential inequalities, including for events of zero probability.
- The kernel is [airyRealLaplaceKernel](https://github.com/sayan-pq/hskpz_bulk/blob/6d381fc4ce64cb8b6afee6690399498ccf7abdd1/HalfSpaceKPZ/Polymer/ACQRealLaplace.lean#L16) at inverse temperature `t^(1/3 : ℝ)`. The signed integral Fredholm coefficients define the exterior traces after removing their alternating sign. The [basis expansion](KPZLDP/Wedge.lean) follows from two applications of Andréief's identity. The operator model uses complex L² of the nonnegative half-line, approximation numbers for singular values, and an extended nonnegative Schatten norm. Lean verifies existence, positivity after sign adjustment, trace class and the trace in every orthonormal basis.
- Derivatives on [0,1] use `iteratedDerivWithin`. The endpoint σ = ∞ in Lemma 4.1 means s = 0. Exterior powers start at L = 1 and the higher series starts at L = 2. Multi-indices take values in `Fin (n+1)` and have sum n. Throughout, n is the natural floor of p plus one, including integer p.
- Remark 1.1 uses the cited one-dimensional simple-walk Gaussian polymer as background. Remark 2.4 is interpreted as the possibility of improving the power 5/6 in (2.20). The printed cross-reference there points to (2.12), whose power is 7/6.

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

## Scope of verification

Of 89 frozen propositions, **80 are proved**, **7 are refuted** and **2 are cited background claims**. The proofs include the [smoothed asymptotic](KPZLDP/Proxy.lean) and [Remark 2.4 with power 1](KPZLDP/SharpCutoff.lean).

Two external results remain statement-only. Neither is a premise of any proof.

- [`lowerTailSpeed`](KPZLDP/Model.lean#L60) records the quadratic speed in (1.4) for the **lower** tail. The paper cites Tsai [68] and Cafasso–Claeys [8].
- [`remark1_1`](KPZLDP/Discussion.lean#L24) records the Gaussian directed polymer comparison attributed to Ben-Ari [3]. The frozen statement specifies a particular simple-walk normalization.
