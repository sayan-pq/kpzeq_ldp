# Original formulations

Each row pairs a printed formulation from [arXiv v2](https://arxiv.org/pdf/1910.09271v2) with its checked counterexample and the replacement in the [correction note](../docs/kpz-corrections.pdf). The [proof graph](dependencies.svg) uses the corrected statements. The audit checks both versions.

| Note | Original formulation | Proof of negation | Corrected statement |
| --- | --- | --- | --- |
| [Note 1](../docs/kpz-corrections.pdf#page=1) | [eq1_15Printed](../KPZLDP/Discussion.lean#L50) | [eq1_15_refuted](../KPZLDP/Discussion.lean#L52) | [variationalFamily](../KPZLDP/Discussion.lean#L70) |
| [Note 2](../docs/kpz-corrections.pdf#page=1) | [lemma1_4](../KPZLDP/Model.lean#L112) | [lemma1_4_refuted](../KPZLDP/Checks.lean#L118) | [fractionalPositive](../KPZLDP/Model.lean#L118) |
| [Note 3](../docs/kpz-corrections.pdf#page=1) | [eq2_23Printed](../KPZLDP/Airy.lean#L120) | [eq2_23_refuted](../KPZLDP/Printed.lean#L33) | [eq2_23Corrected](../KPZLDP/CorrectionStatements.lean#L13) |
| [Note 4](../docs/kpz-corrections.pdf#page=2) | [eq3_5Printed](../KPZLDP/Operators.lean#L99) | [eq3_5_refuted](../KPZLDP/SquareRoot.lean#L67) | [eq3_5Corrected](../KPZLDP/CorrectionStatements.lean#L24) |
| [Note 5](../docs/kpz-corrections.pdf#page=2) | [eq4_5Printed](../KPZLDP/Operators.lean#L129) | [eq4_5_refuted](../KPZLDP/Printed.lean#L48) | [traceSplit](../KPZLDP/Operators.lean#L132) |
| [Note 6](../docs/kpz-corrections.pdf#page=3) | [lemma4_3](../KPZLDP/Fredholm.lean#L64) | [lemma4_3_refuted](../KPZLDP/Checks.lean#L127) | [fixedPointBound](../KPZLDP/Fredholm.lean#L82) |
| [Note 7](../docs/kpz-corrections.pdf#page=3) | [eq4_19Printed](../KPZLDP/Higher.lean#L18) | [eq4_19_refuted](../KPZLDP/ProductOutside.lean#L59) | [integratedBound](../KPZLDP/Higher.lean#L24) |
