# Formalization audit

Date of audit: **21 December 2026**.

## Audit status

This audit compares the current `lean/HilbertTenth/Foundations.lean` and `lean/Main.lean` with the fresh `.3` build recorded in `reports/build-report.md`. The declarations currently in the source expose semantic interfaces and conditional assembly functions. They do not, by themselves, prove the paper's full arithmetic or geometric arguments, implement the algorithms named in those arguments, or establish correctness-preserving Turing reductions.

The paper's conditional claims remain distinct from the Lean declarations:

\[
D_2(K) \equiv_T D_2^+(K)
\equiv_T \bigl(\operatorname{Height}(K),\operatorname{Torsor}_1(K)\bigr),
\]

and the one-way rank reduction

\[
\operatorname{Rank}(K) \le_T D_2^+(K).
\]

The current `RelativeEquivalence` structure contains forward and backward functions, but no correctness-preservation field. Consequently, the compiled body of `theorem43_relative` would establish composition of supplied maps at the Lean type level, not the manuscript's correctness-preserving Turing equivalence.

## Current source inventory

`lean/Main.lean` imports `HilbertTenth.Foundations` and requests printed declarations and axiom lists. The imported source currently contains:

- `PlaneEquation`, evaluation and solution-set definitions; `FiniteGeneratedSubring`; and `NumberFieldPresentation`. The latter uses field and finite-dimensional-over-`ℚ` typeclass assumptions and stores a presentation name; it does not encode effective arithmetic. The task structures below are parameterised only by `[CommRing K]`, so their types do not themselves restrict `K` to a number field.
- `FiniteListComplete` and `ClassificationOutput`, plus `ParameterDescription` with soundness, completeness and an explicit `Set.Infinite (Set.range encode)` field. The proved `solutionSet_eq_range` and `infinite_solutions` lemmas derive semantic consequences from a supplied description. They do not produce that description or classify a concrete system.
- `CurveInput`, `HeightOracle`, `EllipticCurveInput`, `RankOracle` and `ShaPrimaryStability`. These are semantic fields and correctness/stability contracts. They do not implement height, rank, Selmer or descent algorithms. The geometric members of `CurveInput` and `GenusOneCurveInput` have type `Prop`; they are stored propositions, not proof fields certifying the properties.
- `GenusOneCurveInput`, whose `hasKPoint` predicate is defined from the represented equation, and `GenusOneSolubilityOracle`, whose `decide` and `correct` fields specify a Boolean decision procedure and its correctness. This is an explicit torsor-solubility interface, but the source does not provide an implementation of `decide`, a Kummer-image test, or a proof that such an effective solver exists.
- `D2Task`, `D2PlusTask` and `HeightTorsorTask`. The latter includes separate rank, height and genus-one torsor oracle fields.
- `Theorem43Data`, with supplied `d2_to_d2plus` and `d2plus_to_heightTorsor` values; `Theorem53Data`, with supplied height/torsor and Sha-stability values plus a `classify` field; and `Theorem72Data`, with supplied height/torsor and Sha-stability values plus a `subringBridge` field.

`theorem43_relative` composes the two maps supplied in `Theorem43Data`. `theorem53_conditional` applies the supplied `classify` function, which already returns a `ClassificationOutput`. `theorem72_conditional` applies the supplied `subringBridge`, which already returns the requested subring classification output. These theorem bodies do not derive the supplied maps or bridges from the other fields. Their types therefore capture conditional assembly boundaries, not completed proofs of the corresponding manuscript results.

## External inputs and outstanding proof obligations

The current module does not prove or implement the following paper-level inputs and procedures:

1. Effective plane-curve decomposition, elimination, normalization, descent, geometric-genus computation, and effective transport between models.
2. Singularity and boundary analysis, finite exceptional-set construction, and local lifting or Hensel procedures.
3. Genus-zero conic solubility and parameterisation algorithms.
4. The effective height bound `(H)` and the effective form of Faltings-type finiteness used to obtain it.
5. Effective Selmer/descent computation, Mordell--Weil generation from rank, and the primary Tate--Shafarevich stability input `(S)`. `ShaPrimaryStability` names a prime, a Selmer-slope function and eventual equality with the stored rank; it is a supplied contract, not a proof of Tate--Shafarevich finiteness.
6. The genus-one torsor-solubility input `(T)`, including a terminating Kummer-image membership or equivalent decision procedure. The oracle structure is present, but no solver is implemented.
7. Effective `S`-unit and number-field unit algorithms, and the algorithmic transport of charts, exceptional sets and joint-residue conditions in the subring argument.
8. Construction of the opaque `d2_to_d2plus`, `d2plus_to_heightTorsor`, `classify` and `subringBridge` fields from those mathematical inputs.

The source has semantic task definitions and generic classification-output contracts, but does not define a general executable procedure that takes an arbitrary equation system and produces its finite list or infinite parameterisation. The rank data concerns the Jacobian; it is not a substitute for deciding whether a genus-one torsor has a `K`-point.

## Build evidence and source identity

Pinned inputs:

- Lean toolchain: `leanprover/lean4:v4.30.0`.
- Mathlib revision: `c5ea00351c28e24afc9f0f84379aa41082b1188f`.

The retained `reports/build-sha256-3.txt` records archived hashes. Comparing those values with the files now present gives:

| File | Archived manifest SHA-256 | Current SHA-256 | Match |
|---|---|---|---|
| `lean/HilbertTenth/Foundations.lean` | `e14286a635d0f7b0a401076eb0837d0bac067164753cb616f9350ba1adcc2126` | `26d92bf3955ab7caf2a16c3f6915dc8c354e44497766e3dd00452acc2c5e3598` | No |
| `lean/Main.lean` | `651b7c74aee749aadbb4b67fb7738cca1665c5fac92ca13e956f1c80b64bfa1f` | `9f27543f06700dc3a0b51612930ef6127404cc826ed91cf33d0b6166766fb1a0` | No |
| `lean/lakefile.toml` | `8a778b5bd27f265f4582be1ee654213dc7bd802ca73ef674cc130b1231ed3ed4` | `8a778b5bd27f265f4582be1ee654213dc7bd802ca73ef674cc130b1231ed3ed4` | Yes |
| `lean/lean-toolchain` | `54727eec5cba149c18842e6deb5c41b369d66455c93ce135d7d5347c782b2325` | `54727eec5cba149c18842e6deb5c41b369d66455c93ce135d7d5347c782b2325` | Yes |

The archived source hashes are also preserved in `reports/build-sha256-3.txt`. `reports/foundations-v430-final.log` is empty. `reports/main-v430-final.log` contains the three `#print axioms` results but no compiler command or successful-compilation output. Since both principal Lean source hashes differ from the archived values, the retained records do **not** establish that the current source files compiled. No fresh Lean build was run as part of this documentation-only correction.

The recorded axiom output lists `propext`, `Classical.choice` and `Quot.sound` for `theorem43_relative`, `theorem53_conditional` and `theorem72_conditional`. This output concerns the recorded declarations and does not discharge their explicit data parameters or prove the external arithmetic inputs. It must not be read as a certificate that the current source snapshot compiles or that the manuscript's mathematical content is fully formalised.

## Scope note

`lean/Plane/` is not imported by `HilbertTenth.Foundations` and belongs to a historical rational plane-curve project with a different mathematical scope. Its build history is not evidence for the present number-field claims. No claim of complete formalisation is supported by the current source declarations or the retained build records.
