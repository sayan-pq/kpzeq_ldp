# Fractional moments of the Stochastic Heat Equation

Lean 4 statements and proof dependencies for Sayan Das and Li-Cheng Tsai, [arXiv:1910.09271v2](https://arxiv.org/pdf/1910.09271v2), 7 August 2020.

**Theorem 1.2(a)* remains open.** Lean checks that its uniform leading-term and remainder estimates, together with its decomposition, imply both parts of Theorem 1.2. The proof goes through the moment limit, the Markov upper bound and the exponentially tilted lower bound in §5. It also gives the strict-tail version and the extension to any fixed spatial point.

- [Statement index with page, equation and Lean source links](graph/index.md)
- [Full dependency graph](graph/dependencies.svg) · [DOT](graph/dependencies.dot) · [Editable statement and edge list](graph/statements.tsv)
- [Theorem 1.2](KPZLDP/Model.lean#L69) · [Refined estimate](KPZLDP/Moments.lean#L119) · [Checked implication](KPZLDP/Tilt.lean#L242)

## Build and check

Use Git, elan, Python 3.9+ and Graphviz. From a fresh checkout run

```sh
bash scripts/setup.sh
lake build
python3 scripts/graph.py
```

The setup script checks out the pinned full-space SHE library and runs its Mathlib setup and binary cache. The project uses Lean `v4.37.0-rc2` and Mathlib [0c200c9](https://github.com/leanprover-community/mathlib4/commit/0c200c9b54fe785fbaeea52be8f47c60245788bc). Transitive Lake dependencies are pinned in [lake-manifest.json](lake-manifest.json).

The default build includes [independent reference statements](Verification/Reference.lean) and [definitional equality checks](Verification/Compare.lean) for (1.6)–(1.9). These checks share the upstream noise, heat kernel, Airy and Fredholm primitives. They compare the definitions of both statements, including the integrals for the leading and remainder terms, and check the type of the compiled implication.

```lean
import KPZLDP
open KPZLDP

#check moments_of_star  -- theorem1_2aStar → theorem1_2a
#check ldp_of_moments   -- theorem1_2a → theorem1_2b
#check main_of_star     -- theorem1_2aStar → theorem1_2
#print axioms main_of_star
```

## Reading the graph

The 89 propositions cover the numbered results, including the starred refinement, the remarks, all 94 numbered displays plus (1.6-int), and supporting steps. Some displays are definitions or intermediate calculations grouped with their mathematical use. The graph has 122 hand-curated arrows from prerequisites to results. Arrows record the proposed mathematical route, including repairs where required. For each checked reduction the graph script verifies the implication in Lean using its outstanding premises.

| Label | Meaning |
| --- | --- |
| proved | Lean checks a proof of the proposition. |
| reduction | Lean checks a proof conditional on the indicated premises. |
| open | The proposition is defined and awaits a proof. |
| cited | External mathematical input or background result. |
| repair | Proposed replacement for a problematic step, with a proof still due. |
| refuted | Lean checks a counterexample to the printed formulation. |
| review | Printed proof display with an apparent discrepancy. |
| heuristic | A precise interpretation of an informal or conjectural observation. |

The graph script checks declaration coverage, missing or duplicated edges, acyclicity, equation coverage, witness types and rendered node and edge counts. It audits the transitive axioms of the indexed propositions, their witnesses and the two principal implications. The allowlist is `propext`, `Classical.choice` and `Quot.sound`. The script excludes refuted and review nodes as prerequisites. Proposition definitions introduce no proof assumptions into the library.

## Mathematical conventions

- The probability space and the full-line delta-to-point solution come from [hskpz_bulk at 6d381fc](https://github.com/sayan-pq/hskpz_bulk/blob/6d381fc4ce64cb8b6afee6690399498ccf7abdd1/HalfSpaceKPZ/Probability/SHEChaos.lean#L639). At positive time `Z t x` evaluates `fullSHEKernel 0 0 t x` under `whiteNoiseLaw`. The zero extension for nonpositive arguments totalizes the real functions. The delta initial condition is a separate weak L² limit against bounded continuous tests. The mild identity and uniqueness use ordered Wiener chaos.
- The Hopf–Cole height is `log Z`. The observables are `V t = H (2*t) 0 + t/12` and `U t = Z (2*t) 0 * exp (t/12)`. Lean checks positivity, finite positive moments, the equality of their moment expressions and the parabolic spatial shift. Logarithmic limits require eventual positivity. One-sided rate bounds use eventual exponential inequalities, including for events of zero probability.
- The kernel is [airyRealLaplaceKernel](https://github.com/sayan-pq/hskpz_bulk/blob/6d381fc4ce64cb8b6afee6690399498ccf7abdd1/HalfSpaceKPZ/Polymer/ACQRealLaplace.lean#L16) at inverse temperature `t^(1/3 : ℝ)`. The signed integral Fredholm coefficients define the exterior traces after removing their alternating sign. The bridge to the orthonormal basis expansion is an explicit obligation. The operator model uses complex L² of the nonnegative half-line, approximation numbers for singular values, and an extended nonnegative Schatten norm. Existence and trace-class properties of the chosen integral operators are explicit goals.
- Derivatives on [0,1] use `iteratedDerivWithin`. The endpoint σ = ∞ in Lemma 4.1 means s = 0. Exterior powers start at L = 1 and the higher series starts at L = 2. Multi-indices take values in `Fin (n+1)` and have sum n. Throughout, n is the natural floor of p plus one, including integer p.
- Remark 1.1 uses the cited one-dimensional simple-walk Gaussian polymer as background. Remark 2.4 is interpreted as the possibility of improving the power 5/6 in (2.20). The printed cross-reference there points to (2.12), whose power is 7/6.

## Source discrepancies

The following three counterexamples compile in [Checks.lean](KPZLDP/Checks.lean) and [Discussion.lean](KPZLDP/Discussion.lean).

| Printed claim | Issue | Route in the graph |
| --- | --- | --- |
| Lemma 1.4, (1.16) | For the zero variable, n = 1 and α = 0, the left side is 1 under Lean's zero-power convention and the first integral is 0. | `fractionalPositive` restricts the identity to the positive target exponents used in the paper. |
| Lemma 4.3, (4.10) | For k = 1 the projection onto two basis vectors gives 2 on the left and √2 on the right. | `fixedPointBound` uses the absolute diagonal sum for each fixed point. Longer cycles retain the Hilbert–Schmidt bound. |
| (1.15) | Taking the printed negative branch up to 1/4 and zero thereafter satisfies (1.15). At y = 1, choosing ξ = 1 gives 0, above the proposed supremum −11/12. | `variationalFamily` records the positive-rate version. This discussion is independent of the main proof. |

Four additional displays need review. In (2.23) the slope estimate gives the reverse first inequality. The proved quadratic bound `phaseGap_checked` covers both regions in (2.24). The integral Taylor remainder in (3.5)–(3.6) carries a spurious factor 1/2. In (4.5), dropping the logistic weight yields an upper bound. In (4.19), Proposition 4.6 controls the integral of the product, whereas the printed product is outside the integral. The graph also records the absolute weighted integrability required to exchange the series and the integral in §5.

## Remaining proof work

The open route to Theorem 1.2(a)* includes the all-positive-time Fredholm identity (1.10), the positive-exponent fractional identity, the Airy and operator estimates, the exterior-power derivative bounds, summation and the final uniform constants. See the [index](graph/index.md) for the exact propositions and the checked steps available to use.
