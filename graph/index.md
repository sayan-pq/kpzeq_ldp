# Corrected statement index

Page and equation numbers follow [arXiv v2](https://arxiv.org/pdf/1910.09271v2). The [dependency graph](dependencies.svg) incorporates all seven items in the [correction note](../docs/kpz-corrections.pdf). Lean checks them together in [correctionNote_checked](../KPZLDP/Corrections.lean#L46).

## Corrections

| Note | Corrected statement | Lean proof |
| --- | --- | --- |
| [Note 1](../docs/kpz-corrections.pdf#page=1) | [variationalFamily](../KPZLDP/Discussion.lean#L70) | [variationalFamily_checked](../KPZLDP/Variational.lean#L34) |
| [Note 2](../docs/kpz-corrections.pdf#page=1) | [fractionalPositive](../KPZLDP/Model.lean#L118) | [fractionalPositive_checked](../KPZLDP/Fractional.lean#L67) |
| [Note 3](../docs/kpz-corrections.pdf#page=1) | [eq2_23Corrected](../KPZLDP/CorrectionStatements.lean#L13) | [eq2_23Corrected_checked](../KPZLDP/Cutoff.lean#L111) |
| [Note 4](../docs/kpz-corrections.pdf#page=2) | [eq3_5Corrected](../KPZLDP/CorrectionStatements.lean#L24) | [eq3_5Corrected_checked](../KPZLDP/SquareRoot.lean#L63) |
| [Note 5](../docs/kpz-corrections.pdf#page=2) | [traceSplit](../KPZLDP/Operators.lean#L132) | [traceSplit_checked](../KPZLDP/SquareRoot.lean#L73) |
| [Note 6](../docs/kpz-corrections.pdf#page=3) | [fixedPointBound](../KPZLDP/Fredholm.lean#L82) | [fixedPointBound_checked](../KPZLDP/Permutation.lean#L154) |
| [Note 7](../docs/kpz-corrections.pdf#page=3) | [integratedBound](../KPZLDP/Higher.lean#L24) | [integratedBound_checked](../KPZLDP/Wedge.lean#L151) |

For the omitted endpoint of Lemma 1.4, [zeroMoment_integral](../KPZLDP/Corrections.lean#L13) identifies the integral with the probability of a positive value. The [original formulations](printed.md) have a separate record of the counterexamples.

## All statements

Arrows run from prerequisites to results. See the [status key](../README.md#reading-the-graph).

| Paper | Page | Equations | Lean proposition | Status and evidence |
| --- | --- | --- | --- |
| Mild SHE | 1 | 1.1 | [mildEquation](../KPZLDP/Model.lean#L25) | proved [mildEquation_checked](../KPZLDP/Model.lean#L31) |
| Delta initial condition | 1 | 1.3 | [deltaInitial](../KPZLDP/Checks.lean#L19) | proved [deltaInitial_checked](../KPZLDP/Checks.lean#L23) |
| Uniqueness in chaos | 1 |  | [mildUniqueness](../KPZLDP/Checks.lean#L35) | proved [mildUniqueness_checked](../KPZLDP/Checks.lean#L46) |
| Positive continuous version | 1 |  | [continuousVersion](../KPZLDP/Checks.lean#L26) | proved [continuousVersion_checked](../KPZLDP/Checks.lean#L30) |
| Hopf–Cole positivity | 1 | 1.2 | [positiveSHE](../KPZLDP/Model.lean#L35) | proved [positiveSHE_checked](../KPZLDP/Checks.lean#L53) |
| GUE fluctuation law | 2 |  | [gueLimit](../KPZLDP/Model.lean#L55) | proved [gueLimit_checked](../KPZLDP/Main.lean#L13) |
| Lower-tail speed | 2 | 1.4 | [lowerTailSpeed](../KPZLDP/Model.lean#L60) | cited |
| Strict upper tail | 2 | 1.5 | [strictUpperTail](../KPZLDP/Model.lean#L65) | proved [strictUpperTail_checked](../KPZLDP/Main.lean#L51) |
| Remark 1.1 · Gaussian polymer | 2 |  | [remark1_1](../KPZLDP/Discussion.lean#L24) | cited |
| Theorem 1.2 | 3 | 1.6, 1.7 | [theorem1_2](../KPZLDP/Model.lean#L75) | proved [theorem1_2_checked](../KPZLDP/Main.lean#L49) |
| Theorem 1.2(a) · moments | 3 | 1.6 | [theorem1_2a](../KPZLDP/Model.lean#L69) | proved [theorem1_2a_checked](../KPZLDP/Main.lean#L27) |
| Theorem 1.2(b) · upper tail | 3 | 1.7 | [theorem1_2b](../KPZLDP/Model.lean#L73) | proved [theorem1_2b_checked](../KPZLDP/Main.lean#L47) |
| Spatial shear identity | 3 |  | [spatialLaw](../KPZLDP/Model.lean#L82) | proved [spatialLaw_checked](../KPZLDP/Checks.lean#L61) |
| Remark 1.3 · general x | 3 |  | [remark1_3](../KPZLDP/Model.lean#L86) | proved [remark1_3_checked](../KPZLDP/Main.lean#L53) |
| Integer moments | 3 | 1.6-int | [integerMoments](../KPZLDP/Model.lean#L77) | proved [integerMoments_checked](../KPZLDP/Main.lean#L29) |
| Theorem 1.2(a)* · uniform bounds | 4 | 1.8, 1.9 | [theorem1_2aStar](../KPZLDP/Moments.lean#L119) | proved [theorem1_2aStar_checked](../KPZLDP/Main.lean#L24) |
| SHE Laplace formula | 4 | 1.10, 1.11 | [fredholmInput](../KPZLDP/Fredholm.lean#L22) | proved [fredholmInput_checked](../KPZLDP/Crossover.lean#L89) |
| Gumbel smoothing | 4–5 | 1.12, 1.13 | [smoothedIdentities](../KPZLDP/Fredholm.lean#L28) | proved [smoothedIdentities_checked](../KPZLDP/Main.lean#L15) |
| Smoothed exponential rate | 5 |  | [proxyAsymptotic](../KPZLDP/Discussion.lean#L36) | proved [proxyAsymptotic_checked](../KPZLDP/Proxy.lean#L129) |
| Rate solves the supremum problem | 5 | 1.14 | [variationalRate](../KPZLDP/Discussion.lean#L44) | proved [variationalRate_checked](../KPZLDP/Variational.lean#L62) |
| [Note 1](../docs/kpz-corrections.pdf#page=1) · Positive rate and tangent bound | 5 | 1.15 | [variationalFamily](../KPZLDP/Discussion.lean#L70) | proved [variationalFamily_checked](../KPZLDP/Variational.lean#L34) |
| Infinitely many rates | 5 | 1.14, 1.15 | [nonuniqueness](../KPZLDP/Discussion.lean#L66) | proved [nonuniqueness_checked](../KPZLDP/Variational.lean#L66) |
| [Note 2](../docs/kpz-corrections.pdf#page=1) · Lemma 1.4 · positive exponent | 5 | 1.16 | [fractionalPositive](../KPZLDP/Model.lean#L118) | proved [fractionalPositive_checked](../KPZLDP/Fractional.lean#L67) |
| Finite SHE moments | 5–6 |  | [finiteMoments](../KPZLDP/Model.lean#L51) | proved [finiteMoments_checked](../KPZLDP/Checks.lean#L89) |
| Truncation at one | 6 | 2.1, 2.2 | [truncation](../KPZLDP/Moments.lean#L25) | proved [truncation_checked](../KPZLDP/Fractional.lean#L149) |
| First error bound | 6 | 2.3 | [firstError](../KPZLDP/Moments.lean#L29) | proved [firstError_checked](../KPZLDP/Fractional.lean#L190) |
| Differentiate the Laplace formula | 6 | 2.4 | [differentiatedExpansion](../KPZLDP/Moments.lean#L36) | proved [differentiatedExpansion_checked](../KPZLDP/Main.lean#L18) |
| Lemma 2.1 · square-root trick | 7 |  | [lemma2_1](../KPZLDP/Operators.lean#L44) | proved [lemma2_1_checked](../KPZLDP/SquareRoot.lean#L54) |
| Airy primitive | 7 | 2.7 | [airyPrimitive](../KPZLDP/Airy.lean#L21) | proved [airyPrimitive_checked](../KPZLDP/Calculus.lean#L17) |
| Two-sided Airy estimates | 7 | 2.8, 2.9 | [airyBounds](../KPZLDP/Airy.lean#L25) | proved [airyBounds_checked](../KPZLDP/AiryContour.lean#L224) |
| Cubic maximum | 7 | 2.10, 2.11 | [phasePeak](../KPZLDP/Airy.lean#L31) | proved [phasePeak_checked](../KPZLDP/Airy.lean#L35) |
| Lemma 2.2 · full integral | 7 | 2.12 | [lemma2_2](../KPZLDP/Airy.lean#L64) | proved [lemma2_2_checked](../KPZLDP/AiryContour.lean#L243) |
| Three saddle regions | 8 | 2.13–2.19 | [saddleEstimates](../KPZLDP/Airy.lean#L77) | proved [saddleEstimates_checked](../KPZLDP/AiryContour.lean#L241) |
| Lemma 2.3 · truncated integral | 9 | 2.20 | [lemma2_3](../KPZLDP/Airy.lean#L101) | proved [lemma2_3_checked](../KPZLDP/AiryContour.lean#L244) |
| Remark 2.4 · improved power | 9 | 2.20 | [remark2_4](../KPZLDP/Discussion.lean#L76) | proved [remark2_4_checked](../KPZLDP/SharpCutoff.lean#L111) |
| Truncation and mean value | 9 | 2.21, 2.22 | [truncatedSaddle](../KPZLDP/Airy.lean#L108) | proved [truncatedSaddle_checked](../KPZLDP/AiryContour.lean#L242) |
| [Note 3](../docs/kpz-corrections.pdf#page=1) · Small cutoff · half-Gaussian bound | 9 | 2.23 | [eq2_23Corrected](../KPZLDP/CorrectionStatements.lean#L13) | proved [eq2_23Corrected_checked](../KPZLDP/Cutoff.lean#L111) |
| Quadratic gap on both regions | 9 | 2.24 | [phaseGap](../KPZLDP/Airy.lean#L128) | proved [phaseGap_checked](../KPZLDP/Airy.lean#L132) |
| Gaussian cutoff | 9 | 2.25 | [gaussianCutoff](../KPZLDP/Airy.lean#L142) | proved [gaussianCutoff_checked](../KPZLDP/Calculus.lean#L36) |
| Kernel rescaling and jets | 9–10 | 3.1–3.4 | [kernelCalculus](../KPZLDP/Operators.lean#L63) | proved [kernelCalculus_checked](../KPZLDP/Calculus.lean#L90) |
| Trace class and signed positivity | 10 |  | [kernelOperators](../KPZLDP/Operators.lean#L75) | proved [kernelOperators_checked](../KPZLDP/SquareRoot.lean#L61) |
| Lemma 3.1 · Schatten derivative | 10 |  | [lemma3_1](../KPZLDP/Operators.lean#L83) | proved [lemma3_1_checked](../KPZLDP/SquareRoot.lean#L68) |
| [Note 4](../docs/kpz-corrections.pdf#page=2) · Full Taylor remainder · half in the bound | 10 | 3.5, 3.6 | [eq3_5Corrected](../KPZLDP/CorrectionStatements.lean#L24) | proved [eq3_5Corrected_checked](../KPZLDP/SquareRoot.lean#L63) |
| Consequence for the Schatten limit | 10 | 3.5, 3.6 | [integralRemainder](../KPZLDP/Operators.lean#L100) | proved [integralRemainder_checked](../KPZLDP/SquareRoot.lean#L65) |
| Diagonal traces | 10 | 3.7, 3.8 | [traceFormulas](../KPZLDP/Operators.lean#L105) | proved [traceFormulas_checked](../KPZLDP/SquareRoot.lean#L62) |
| Leading term split | 10 | 2.5, 3.9, 3.10 | [leadingSplit](../KPZLDP/Moments.lean#L56) | proved [leadingSplit_checked](../KPZLDP/SquareRoot.lean#L90) |
| Proposition 3.2 · leading bounds | 11 | 3.11, 3.12 | [proposition3_2](../KPZLDP/Moments.lean#L98) | proved [proposition3_2_checked](../KPZLDP/SquareRoot.lean#L71) |
| Beta evaluation | 11 | 3.14 | [betaIntegral](../KPZLDP/Moments.lean#L64) | proved [betaIntegral_checked](../KPZLDP/Beta.lean#L76) |
| Leading integral | 11 | 3.13 | [leadingIntegral](../KPZLDP/Moments.lean#L71) | proved [leadingIntegral_checked](../KPZLDP/SquareRoot.lean#L69) |
| Leading tail estimates | 11 | 3.15, 3.16 | [leadingTail](../KPZLDP/Moments.lean#L80) | proved [leadingTail_checked](../KPZLDP/SquareRoot.lean#L70) |
| Lemma 4.1 · trace bounds | 11 | 4.1, 4.2 | [lemma4_1](../KPZLDP/Operators.lean#L116) | proved [lemma4_1_checked](../KPZLDP/SquareRoot.lean#L74) |
| [Note 5](../docs/kpz-corrections.pdf#page=2) · Upper bound for the weighted Airy tail | 12 | 4.3–4.5 | [traceSplit](../KPZLDP/Operators.lean#L132) | proved [traceSplit_checked](../KPZLDP/SquareRoot.lean#L73) |
| Proposition 4.2 · sum criterion | 12 |  | [proposition4_2](../KPZLDP/Fredholm.lean#L39) | proved [proposition4_2_checked](../KPZLDP/Differentiate.lean#L95) |
| Exterior trace in an ONB | 12 | 4.7 | [wedgeExpansion](../KPZLDP/Fredholm.lean#L120) | proved [wedgeExpansion_checked](../KPZLDP/Wedge.lean#L143) |
| Cycles of length ≥ 2 | 13 | 4.11 | [cycleBound](../KPZLDP/Fredholm.lean#L75) | proved [cycleBound_checked](../KPZLDP/Permutation.lean#L185) |
| [Note 6](../docs/kpz-corrections.pdf#page=3) · Lemma 4.3 · fixed points use diagonal sums | 13 | 4.10 | [fixedPointBound](../KPZLDP/Fredholm.lean#L82) | proved [fixedPointBound_checked](../KPZLDP/Permutation.lean#L154) |
| Lemma 4.4 · exterior derivatives | 13 | 4.8, 4.9, 4.12 | [lemma4_4](../KPZLDP/Fredholm.lean#L133) | proved [lemma4_4_checked](../KPZLDP/Wedge.lean#L147) |
| Differentiate each minor | 13–14 | 4.13, 4.14 | [minorDifferentiation](../KPZLDP/Fredholm.lean#L125) | proved [minorDifferentiation_checked](../KPZLDP/SquareRoot.lean#L75) |
| Proposition 4.5 · derivative series | 14 | 4.6, 4.15, 4.16 | [proposition4_5](../KPZLDP/Fredholm.lean#L152) | proved [proposition4_5_checked](../KPZLDP/Wedge.lean#L149) |
| Eigenbasis expansion | 14 | 4.17, 4.18 | [spectralExpansion](../KPZLDP/Fredholm.lean#L143) | proved [spectralExpansion_checked](../KPZLDP/Wedge.lean#L148) |
| [Note 7](../docs/kpz-corrections.pdf#page=3) · One integral of the trace product | 15 | 4.19, 2.6 | [integratedBound](../KPZLDP/Higher.lean#L24) | proved [integratedBound_checked](../KPZLDP/Wedge.lean#L151) |
| Proposition 4.6 · product bound | 15 | 4.20 | [proposition4_6](../KPZLDP/Higher.lean#L81) | proved [proposition4_6_checked](../KPZLDP/SquareRoot.lean#L93) |
| Change variables to σ | 15 | 4.21–4.24 | [exponentialReduction](../KPZLDP/Higher.lean#L42) | proved [exponentialReduction_checked](../KPZLDP/SquareRoot.lean#L91) |
| Five regions of M | 15–16 | 4.25–4.31 | [exponentCases](../KPZLDP/Higher.lean#L51) | proved [exponentCases_checked](../KPZLDP/Exponents.lean#L151) |
| Exponential gaps | 16–17 |  | [exponentGaps](../KPZLDP/Higher.lean#L70) | proved [exponentGaps_checked](../KPZLDP/Exponents.lean#L46) |
| Proposition 4.7 · remainder sum | 17 | 4.32 | [proposition4_7](../KPZLDP/Higher.lean#L108) | proved [proposition4_7_checked](../KPZLDP/Wedge.lean#L155) |
| Multinomial estimate | 17 |  | [multinomialSum](../KPZLDP/Higher.lean#L91) | proved [multinomialSum_checked](../KPZLDP/Combinatorics.lean#L31) |
| Factorial majorant | 17 | 4.33 | [higherSeriesBound](../KPZLDP/Higher.lean#L100) | proved [higherSeriesBound_checked](../KPZLDP/Wedge.lean#L153) |
| Sum the majorant | 17 |  | [summationBound](../KPZLDP/Higher.lean#L96) | proved [summationBound_checked](../KPZLDP/Combinatorics.lean#L70) |
| Absolute integral majorant | 17–18 |  | [weightedSummability](../KPZLDP/Moments.lean#L105) | proved [weightedSummability_checked](../KPZLDP/Wedge.lean#L156) |
| Integrate the derivative series | 18 | 2.5, 2.6 | [integratedSeries](../KPZLDP/Moments.lean#L111) | proved [integratedSeries_checked](../KPZLDP/Wedge.lean#L158) |
| Exact moment decomposition | 18 |  | [decomposition](../KPZLDP/Moments.lean#L115) | proved [decomposition_checked](../KPZLDP/Main.lean#L21) |
| Markov inequality | 18 |  | [markovBound](../KPZLDP/Tail.lean#L19) | proved [markovBound_checked](../KPZLDP/Reductions.lean#L112) |
| Upper bound for each p | 18 | 5.1 | [eq5_1](../KPZLDP/Tail.lean#L22) | proved [eq5_1_checked](../KPZLDP/Main.lean#L31) |
| Optimize the cubic | 18 |  | [legendre](../KPZLDP/Tail.lean#L25) | proved [legendre_checked](../KPZLDP/Reductions.lean#L127) |
| Optimized upper bound | 18 |  | [ldpUpper](../KPZLDP/Tail.lean#L28) | proved [ldpUpper_checked](../KPZLDP/Main.lean#L33) |
| Change of measure | 18 | 5.2 | [eq5_2](../KPZLDP/Tail.lean#L38) | proved [eq5_2_checked](../KPZLDP/Tilt.lean#L37) |
| Tilted Markov inequalities | 18 |  | [tiltedTails](../KPZLDP/Tail.lean#L44) | proved [tiltedTails_checked](../KPZLDP/Tilt.lean#L95) |
| Left tilted tail | 18 | 5.3 | [eq5_3](../KPZLDP/Tail.lean#L61) | proved [eq5_3_checked](../KPZLDP/Main.lean#L35) |
| Right tilted tail | 18 | 5.4 | [eq5_4](../KPZLDP/Tail.lean#L65) | proved [eq5_4_checked](../KPZLDP/Main.lean#L37) |
| Choose a common tilt | 18 |  | [negativeExponents](../KPZLDP/Tail.lean#L69) | proved [negativeExponents_checked](../KPZLDP/Tilt.lean#L158) |
| Mass of the tilted window | 18 |  | [tiltedConcentration](../KPZLDP/Tail.lean#L73) | proved [tiltedConcentration_checked](../KPZLDP/Main.lean#L39) |
| Lower bound with ε | 18 |  | [lowerWithSlack](../KPZLDP/Tail.lean#L76) | proved [lowerWithSlack_checked](../KPZLDP/Main.lean#L42) |
| Limit as ε decreases to zero | 18 |  | [ldpLower](../KPZLDP/Tail.lean#L82) | proved [ldpLower_checked](../KPZLDP/Main.lean#L45) |
