# Formalization audit

Date of audit: **22 December 2026**.

## Audit status

This audit compares the current `lean/HilbertTenth/Foundations.lean` and `lean/Main.lean` with the two fresh builds recorded in `reports/build-report.md`. The declarations currently in the source expose semantic interfaces and conditional assembly functions. They do not, by themselves, prove the paper's full arithmetic or geometric arguments, implement the algorithms named in those arguments, or establish correctness-preserving Turing reductions.

The paper's conditional claims remain distinct from the Lean declarations:

\[
D_2(K) \equiv_T D_2^+(K)
\equiv_T \bigl(\operatorname{Height}(K),\operatorname{Torsor}_1(K)\bigr),
\qquad
D_2(K) \equiv_T D_2^+(K)
\equiv_T \bigl(\operatorname{Height}(K),\operatorname{Rank}(K)\bigr),
\]

and the one-way rank reduction

\[
\operatorname{Rank}(K) \le_T D_2^+(K).
\]

The plain `RelativeEquivalence` structure contains forward and backward functions, but no correctness-preservation or termination field. Consequently, the compiled body of `theorem43_relative` establishes composition of supplied maps at the Lean type level, not a manuscript-level correctness-preserving Turing equivalence. `OracleProducts.lean` separately defines the two displayed targets, while the legacy `HeightTorsorTask` remains as a bundled compatibility interface. The certified variants add explicit inverse laws for supplied maps, but no arithmetic construction or oracle protocol.

## Current source inventory

`lean/Main.lean` imports the aggregate `HilbertTenth` module and requests printed declarations and axiom lists. The aggregate imports the current number-field modules and the historical `Plane` archive. The imported source currently contains:

- `PlaneEquation`, evaluation and solution-set definitions; `FiniteGeneratedSubring`; and `NumberFieldPresentation`. The latter uses field and finite-dimensional-over-`ℚ` typeclass assumptions and stores a presentation name; it does not encode effective arithmetic. The task structures below are parameterised only by `[CommRing K]`, so their types do not themselves restrict `K` to a number field.
- `FiniteListComplete` and `ClassificationOutput`, plus `ParameterDescription` with soundness, completeness and an explicit `Set.Infinite (Set.range encode)` field. The proved `solutionSet_eq_range` and `infinite_solutions` lemmas derive semantic consequences from a supplied description. They do not produce that description or classify a concrete system.
- `CurveInput`, `HeightOracle`, `EllipticCurveInput`, `RankOracle` and `ShaPrimaryStability`. These are semantic fields and correctness/stability contracts. They do not implement height, rank, Selmer or descent algorithms. The geometric members of `CurveInput` and `GenusOneCurveInput` have type `Prop`; they are stored propositions, not proof fields certifying the properties.
- `GenusOneCurveInput`, whose `hasKPoint` predicate is defined from the represented equation, and `GenusOneSolubilityOracle`, whose `decide` and `correct` fields specify a Boolean decision procedure and its correctness. This is an explicit torsor-solubility interface, but the source does not provide an implementation of `decide`, a Kummer-image test, or a proof that such an effective solver exists.
- `D2Task`, `D2PlusTask` and the legacy `HeightTorsorTask`. The latter includes separate rank, height and genus-one torsor oracle fields.
- `OracleProducts.lean` defines the manuscript's two separate product tasks, `(Height, Torsor₁)` and `(Height, Rank)`, with corresponding assembly lemmas. `CertifiedContracts.lean` adds `CertifiedRelativeEquivalence`, whose inverse laws certify the supplied maps as mutually inverse at the task-object level.
- `Theorem43Data`, with supplied `d2_to_d2plus` and bundled-target data; the separate product data structures in `OracleProducts.lean`; `Theorem53Data`, with supplied height/torsor and Sha-stability values plus a `classify` field; and `Theorem72Data`, with supplied height/torsor and Sha-stability values plus a `subringBridge` field.

`theorem43_relative` composes the two maps supplied in `Theorem43Data`. The separate product lemmas compose the corresponding supplied maps, and the certified variants additionally replay their explicit inverse laws. None of these theorem bodies constructs the arithmetic or geometric bridges, defines an oracle-call protocol, or proves termination. `theorem53_conditional` applies the supplied `classify` function, which already returns a `ClassificationOutput`. `theorem72_conditional` applies the supplied `subringBridge`, which already returns the requested subring classification output. These theorem types capture conditional assembly boundaries, not completed proofs of the manuscript's deep arithmetic results.

## External inputs and outstanding proof obligations

The current module does not prove or implement the following paper-level inputs and procedures:

1. Effective plane-curve decomposition, elimination, normalization, descent, geometric-genus computation, and effective transport between models.
2. Singularity and boundary analysis, finite exceptional-set construction, local chart/residue computation, and local-emptiness semidecision.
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

The release evidence is summarized in `reports/build-report.md`. The two independent fresh
builds ran against the frozen Lean source and pinned dependency manifest, and both returned exit
code `0` for the library build and the `Main.lean` check. The public `SHA256SUMS` file is
generated from the final tracked release tree after the source freeze; private worker logs and
intermediate manifests are not part of the public release.

The two independent fresh builds completed with `lake build HilbertTenth` and `lake env lean Main.lean` both returning exit code `0`. Their completion times and pinned environment are recorded in `reports/build-report.md`. The successful build certifies the released Lean source and its interface layer; it does not discharge the external arithmetic contracts listed above.

The recorded axiom output lists `propext`, `Classical.choice` and `Quot.sound` for `theorem43_relative`, `theorem53_conditional` and `theorem72_conditional`. This output concerns the recorded declarations and does not discharge their explicit data parameters or prove the external arithmetic inputs. The successful builds certify compilation of the released Lean source and its interface layer;
they do not prove the external arithmetic contracts or the full manuscript-level mathematics.

## Scope note

The aggregate `lean/HilbertTenth.lean` imports `lean/Plane/` for compilation, but those declarations belong to a historical rational plane-curve project with a different mathematical scope. Their build is not evidence for the present number-field bridge. No claim of complete formalisation is supported by the current source declarations or the retained build records.
