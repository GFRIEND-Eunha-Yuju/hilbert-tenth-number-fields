# Formalization audit

Date of audit: **20 December 2026**.

## Source and toolchain

- Revised PDF: `paper/main.pdf`
- Revised PDF SHA-256: `cd57d72b0b9c64780e5c8ede6a72589f7678aa17b6fd2572cf65dd796c8c574f`
- Original input PDF SHA-256: `eeae25f8e3c33c3b3ccfe61a5ee8cbd4291a74c9e37516b50a597fabbdcdae73`
- Lean toolchain: `leanprover/lean4:v4.30.0`
- Mathlib revision: `c5ea00351c28e24afc9f0f84379aa41082b1188f`
- Nero scientific-writing revision: `30754386c9c58ad5e8f6fe9639bd3e38df348c15`
- Build host: `ZhangLabCQMU-3` (`172.16.47.3`)

## Files checked

| File | SHA-256 | Checked role |
|---|---|---|
| `lean/HilbertTenth/Foundations.lean` | `e14286a635d0f7b0a401076eb0837d0bac067164753cb616f9350ba1adcc2126` | Semantic structures and assembly lemmas |
| `lean/Main.lean` | `651b7c74aee749aadbb4b67fb7738cca1665c5fac92ca13ca956f1c80b64bfa1f` | Axiom printout entry point |
| `lean/lakefile.toml` | `8a778b5bd27f265f4582be1ee654213dc7bd802ca73ef674cc130b1231ed3ed4` | Pinned Mathlib dependency |
| `lean/lean-toolchain` | `54727eec5cba149c18842e6deb5c41b369d66455c93ce135d7d5347c782b2325` | Lean version pin |

## What compiled

`Foundations.lean` and `Main.lean` compile on the recorded `.3` environment. `Main.lean` reports
only:

```text
HilbertTenth.theorem43_relative depends on:
[propext, Classical.choice, Quot.sound]
HilbertTenth.theorem53_conditional depends on:
[propext, Classical.choice, Quot.sound]
HilbertTenth.theorem72_conditional depends on:
[propext, Classical.choice, Quot.sound]
```

No project-specific `axiom`, `sorry`, or `admit` is used in the current entry point. The standard
logical axioms listed above are not proofs of the external arithmetic inputs.

## Formalized boundary

The current release formally verifies:

- the typed semantic definitions for equations and solution sets;
- finite classification outputs and their soundness/completeness contracts;
- the `HeightOracle`, `RankOracle`, and `ShaPrimaryStability` interfaces;
- the three conditional assembly theorems that return a classification output from supplied data.

The current release does not formally re-prove:

- effective geometric decomposition, normalization, genus computation, or local Hensel procedures;
- Faltings finiteness, Selmer/descent algorithms, Mordell--Weil generation, or height bounds;
- the Tate--Shafarevich primary finiteness input `(S)`;
- the effective `S`-unit theorem and number-field unit algorithms;
- the full algorithmic transport of every manuscript chart and exceptional set.

Those items are stated as explicit external inputs or bridge fields. This is the formalization claim
made by the paper and README; no stronger claim is warranted by the compiled source.

## Historical archive

`lean/Plane/` belongs to an earlier rational plane-curve project. It is not imported by
`HilbertTenth.Foundations`, and its previous clean rebuild is not used as evidence that the present
arbitrary-number-field statements are fully formalized.
