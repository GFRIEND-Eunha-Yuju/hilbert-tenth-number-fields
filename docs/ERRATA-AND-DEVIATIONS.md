# Errata and deviations

This record summarizes the verified deviations between the manuscript's conditional claims and
the current Lean release. It is part of the v0.2.0 publication record.

## Count

The release records **five** formalization deviations.

| # | Source item | Verified deviation | Release treatment |
|---:|---|---|---|
| 1 | Theorem 4.3 | The current `HeightTorsorTask` bundles rank, height, and torsor data, while the manuscript displays two separate product tasks. | The audit states the mismatch; no stronger equivalence is claimed in Lean. |
| 2 | Relative reductions | `RelativeEquivalence` stores maps but no correctness-preservation field. | `theorem43_relative` is described as composition of supplied maps. |
| 3 | Number-field input | `NumberFieldPresentation` records a presentation name and typeclass assumptions, not a complete effective field encoding. | The paper keeps effective presentation as an explicit contract. |
| 4 | Classification bridges | `classify` and `subringBridge` are supplied output-producing fields. | The assembly theorems do not claim to derive the algorithms. |
| 5 | Deep arithmetic | Height, Selmer, torsor, Mordell--Weil, unit, residue, and geometric algorithms are not fully formalized. | These remain named hypotheses or outstanding obligations in the paper and audit. |

The deviations preserve source-to-statement fidelity. No binder, quantifier, hypothesis, conclusion,
or endpoint condition was weakened during the public scrub. The full discussion is in
`reports/formalization-audit.md`.
