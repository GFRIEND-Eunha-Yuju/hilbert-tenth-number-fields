# Phase 1 closure matrix for the binary Hilbert-Tenth formalisation

**Status:** working audit and freeze specification; not a proof certificate and not a Phase 2 admission record.

**Repository:** `hilbert-tenth-number-fields`

**Pinned implementation baseline:** Lean 4.30.0; Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`.

**Nero-Lean decision currently on record:** `action=paper`, Phase 1 only, FRS 48--65, with failed gates for computational validation, trusted implementation, and freezing of core definitions/declarations/shared witnesses.

## 1. Evidence boundary

The 22 `phase1-06` notes are mathematical review material. They supply proof sketches and candidate finite certificates for selected branches. They do not by themselves provide executable implementations, complete source-level proofs, Lean declarations, or independent validation of every cited theorem. The current Lean source has semantic interfaces and conditional assembly lemmas. This matrix records the exact closure obligations needed before adding Lean implementations under the Nero-Lean process.

The following statements are therefore deliberately excluded from the evidence claim:

- a complete effective decomposition of every input plane curve;
- a general terminating algorithm for all number-field arithmetic tasks used by the manuscript;
- an unconditional height, Selmer, torsor, Mordell--Weil, unit-equation, or residue algorithm;
- a correctness-preserving Turing reduction merely because a `RelativeEquivalence` value is supplied;
- a complete formalisation merely because the current project builds.

## 2. Contract freeze

Each row must become one frozen data type with a finite encoding, a finite verifier, a soundness theorem, a completeness/existence theorem where claimed, and an explicit termination argument. A paper-level existence proof does not replace the finite verifier.

| ID | Contract | Required finite input and output | Soundness obligation | Completeness / termination obligation | Current status |
|---|---|---|---|---|---|
| F | Presented number field | Monic integer polynomial code, irreducibility certificate or bounded rejection record, canonical element tuples, exact operations | Accepted codes define the stated field; operations and equality agree with the quotient field | Bounded irreducibility search is complete; canonical tuple normalization is total; embedding and image tests terminate | Paper sketch in `01-field.md`; no Lean encoding |
| Z | Affine/projective zero-dimensional certificate | Equations, localizer, annihilating univariate polynomials, quotient-rank data, explicit root lists, projective chart tags | Every listed point satisfies equations and open conditions; empty certificate implies the ideal is top; rank certificate bounds geometric support | The verifier is finite; geometric zero-dimensionality/emptiness implies a certificate occurs in the fair enumeration | Paper sketch in `02-zero.md`; scalar-extension and rank bridges missing |
| C | Finite chart cover | Chart equations, open conditions, inverse maps, power identities, projective overlap/minor certificates | Accepted certificates give a cover and mutually inverse maps on the stated opens | Existence of a finite encoded cover for every claimed input; complete enumeration and decidable coefficient checks | Paper sketch in `03-charts.md`; scheme-level completeness missing |
| G | Smooth projective geometric curve model | Projective model, normalization record, finite boundary and singular set, smoothness/geometric-integrality checks, Hilbert polynomial/genus record | The model is smooth, projective and geometrically integral; open maps agree with the input | Effective normalization and exhaustive certificate search terminate; genus computation is connected to the model | Paper sketch in `04-genus.md`; normalization and Hilbert-polynomial bridge unformalized |
| D | Galois descent/decomposition | Finite extension, group action, branch records, fixed-branch records, exceptional set, chart maps | The transported charts and fixed loci represent exactly the claimed rational points | Existence of finite encoded records; every verifier is decidable and fair search reaches a valid record | Paper sketch in `05-descent.md`; finite algebra primitives and descent witnesses absent |
| Q | Conic decision/parameterisation | Either a rational point certificate or a real/finite-place local obstruction certificate; optional parametrisation maps | Point certificate evaluates to zero; local obstruction has no primitive local zero; parametrisation is inverse on its charts | Hasse--Minkowski plus finite-place compactness yields a finite negative certificate; fair search terminates | Paper sketch in `06-conic.md`; local arithmetic and lifting proof not in Lean |
| H | Height input | A uniform height bound program with a proof that every positive-genus input point is below its output bound | Output bound contains every required rational point | Program terminates uniformly for the stated input class | External contract `(H)`; no construction |
| T | Genus-one torsor solubility | Effective projective torsor model, decision program, finite positive/negative certificates | Program answers exactly whether `C(K)` is nonempty | Program terminates without a supplied rational point | External contract `(T)`; no solver |
| A | Genus-one action and local predicates | Torsor action, base point after positive decision, finite deletion set, projective maps, common residue period, Boolean predicate | Same rational point is used across all local predicates; residue labels are sound | Finite subdivision terminates and produces a common period; no residue box is treated as a rational witness | `11-one-local.md` is conditional on supplied models and maps |
| S | Selmer/rank stability | Prime, labelled Selmer outputs, slope function, maps to torsors, stabilization witness | Stable slope equals the Jacobian rank under the stated theorem | Each Selmer stage is computable; dovetailing stops at a certified stable stage | `(S)` plus `12-oracles.md`, `13-slope.md`; no effective theorem closure |
| M | Mordell--Weil generators | Rank, quotient representatives, finite division fibres, height descent data | Returned points generate the full Mordell--Weil group | Quotient enumeration and height descent terminate and prove generation | `10-generators.md`; supplied arithmetic input |
| P | Pole/integrality reduction | Effective model, finite poles and bad places, local valuation/residue records | Coordinate membership is equivalent to the listed finite local conditions | Bad-place/conductor computation and all local tests terminate | `16-poles.md`, `19-conductor.md`; upstream model arithmetic missing |
| U | Unit/S-unit solver | Field, support, generators or equivalent membership oracle, normalized equation and finite candidate bound | Every returned candidate satisfies the original equation and support constraints | Győry--Yu bound plus exact filtering is complete; actual subring membership is decidable | `17-integral-one.md`, `21-split.md`, `22-unit.md`; genus-one and upstream conic branches remain open |
| R | Reduced finite algebra and joint residue data | Reduced finite-dimensional algebra, number-field factor records, finite quotient, residue representatives | Product decomposition and joint residue tests preserve the original solution predicate | Effective factorization and finite quotient computation terminate | `20-reduced.md`; no source-level implementation |
| O | Classification output | Finite list or total parameter map, finite exclusions, witness and infinitude proof | Every output point is a solution and every finite/infinite claim is true | Finite branch is complete; infinite branch has a total parameter domain, completeness, and actual solution witness | `15-output.md`; current `ClassificationOutput` is semantic only |
| B | Subring bridge | One shared `c`, finite quotient, subring image, residue maps, curve branch outputs | All coordinate and component tests use the same subring data | Bridge is constructed from F/Q/G/D/P/U/R and terminates | `Theorem72Data.subringBridge` is currently supplied |

## 3. Shared witnesses that must be identical across the proof

The following data cannot be independently re-chosen in separate lemmas:

1. one canonical presented-number-field code and one exact arithmetic implementation;
2. one curve decomposition, exceptional set, genus assignment, and compatible chart maps for each input;
3. one projective genus-one model, Jacobian, torsor action, divisor class, and finite-fibre maps;
4. one label-to-torsor map for every Selmer output and the corresponding Kummer proof;
5. one subring scaling constant, finite quotient, subring image and residue representative system;
6. one classification output object with a finite completeness proof or a total infinite parameterisation and a concrete solution witness.

A later Lean theorem may use a shared witness only through a named structure whose compatibility fields have already been proved. Separate opaque functions of the desired result do not satisfy this requirement.

## 4. Current source boundary after the v0.2.0 correction pass

The frozen source corrects the earlier task-shape mismatch but does not close the algorithmic
contracts above:

- `Foundations.lean` retains `HeightTorsorTask` as a legacy bundle; `OracleProducts.lean` now
  gives separate `(Height, Torsor₁)` and `(Height, Rank)` target structures;
- plain `RelativeEquivalence` still contains maps without correctness-preservation or termination
  fields; certified variants add two-sided inverse laws to supplied maps, not oracle semantics;
- `Theorem43Data` and the separate product data structures supply bridge maps; their assembly
  theorems compose supplied data rather than construct arithmetic reductions;
- `Theorem53Data.classify` and `Theorem72Data.subringBridge` still supply classification outputs;
- number-field finite encodings, verifiers, shared witnesses and proof of bridge completeness remain
  open obligations.

Any later implementation must state the input/output encoding, oracle-call semantics, correctness
preservation and termination for each reduction. The separate product types repair the earlier
type-shape mismatch only; they do not satisfy these Phase 1 closure requirements.

## 5. Dependency order for the next gate

```text
F
├── Z ── C ── G ── D
│        └──── Q
├── P ── U ── R
├── T ── A ── M
└── S ─────────┘
       H
F + Z/C/G/D/Q + H/T/S/M + P/U/R
                ↓
        O and B classification bridges
                ↓
        frozen Lean signatures and Phase 2 trial
```

The first admissible implementation slice is the finite algebraic certificate layer `(F, Z, C)` with no hidden oracle. It must be accepted on a supplied finite chart before the geometry search is generalized. A proposed lemma about a certificate is useful only after its certificate type and verification predicate are frozen.

## 6. Phase 1 acceptance checklist

Before changing `action` away from `paper`, the project needs all of the following evidence:

- exact source-level statements and applicability conditions for every external theorem used in the main proof;
- finite encodings and finite verifiers for every certificate in rows F--O;
- a proof that the negative branch of each claimed decision procedure terminates;
- one coherent set of shared witnesses and compatibility fields;
- an explicit compatibility decision for Lean 4.30.0 plus the pinned Mathlib revision;
- a real presented-number-field input passing the hardest frozen certificate step and one downstream call;
- a fresh build and replay on both `.3` and `.1` after the signatures are frozen;
- Nero-Lean FRS lower bound at least 80 and all hard gates passed.

Until these artifacts exist, a new assembly theorem would enlarge the interface without closing the proof. The current correct action is to complete the paper-level certificate contracts and their evidence ledger, then rerun the Nero-Lean gate.
