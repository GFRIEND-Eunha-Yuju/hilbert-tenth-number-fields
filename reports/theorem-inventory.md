# Theorem inventory

This inventory follows the revised manuscript in `paper/`. The status column distinguishes a
mathematical statement or proof written in the manuscript from a Lean theorem that is actually
compiled in the current snapshot. The torsor-aware rows are deliberate: rank describes the
Jacobian, while genus-one solubility also depends on the torsor class.

| Manuscript item | Role | Assumptions or external inputs | Lean status |
|---|---|---|---|
| Effective curve decomposition lemma | Decomposes a locally closed curve of geometric dimension at most one into finite exceptions and smooth projective geometrically integral pieces | Effective elimination, normalization, Galois descent, genus computation | Exposed as the `CurveInput`/bridge contract; the geometric algorithm is an external input |
| Local stability lemma | Turns finite local tests into clopen residue conditions with computable stable depth and certificates | Local models, compactness, finite chart/residue subdivision and exact valuation tests | Described in the manuscript; not re-proved as a general Mathlib library theorem |
| Fibre deletion lemma | Removes finitely many bad vertical fibres while staying in two variables | Effective coprime choice and explicit chart identities | Used in the manuscript proof; represented by the curve bridge rather than an executable Lean map |
| Height from existence proposition | Reduces effective height bounds to the positive-genus existence oracle | Faltings finiteness and effective curve presentation; hypothesis `(H)` | Assembly dependency recorded by `HeightOracle`; deep theorem external |
| Rank from existence proposition | Extracts a rank computation from positive-genus existence through soluble elliptic/Selmer branches | Effective descent, torsor models, elliptic-curve arithmetic; rank is only a one-way reduction | Rank is represented by `RankOracle`; the descent implementation is external |
| Genus-one torsor-solubility proposition | Decides whether a genus-one curve `C/K` has a `K`-point by deciding whether `[C]` is trivial in `H^1(K, Jac(C))` | Effective torsor solver `(T)`, such as descent plus a terminating Kummer-image or local-global contract | `GenusOneSolubilityOracle` is an explicit semantic interface; no solver or Kummer-image implementation is supplied, and it must not be inferred from `RankOracle` |
| Effective generators from rank lemma | Produces Mordell--Weil generators from a rank value | Effective descent and height descent | Manuscript proof only; interface is visible in the rank/classification contracts |
| Genus-one classification proposition | Classifies rational points under finite local tests as finite cosets plus exclusions after the `K`-point branch has been certified | `(T)` for torsor solubility, rank/generator algorithm, and local stability | Assembly dependency is visible only through the supplied bridge; no general executable torsor or coset solver is claimed |
| Relative equivalence theorem | `D₂(K) ≡T D₂⁺(K) ≡T (Height(K), Torsor₁(K))` and `D₂(K) ≡T D₂⁺(K) ≡T (Height(K), Rank(K))` | Curve reductions, effective height input `(H)`, effective genus-one torsor input `(T)`, and genus-zero branches | `OracleProducts.lean` defines both separate product targets and their assembly lemmas. Plain `RelativeEquivalence` has no correctness or termination fields; certified variants add inverse laws but still require the bridge maps as external data. |
| Rank reduction proposition | Gives the one-way reduction `Rank(K) ≤T D₂⁺(K)` | Positive-genus existence oracle plus the rank extraction construction | Not a separate compiled theorem in the current snapshot; the reduction is a manuscript-level contract |
| Dovetailed rank computation proposition | Uses primary Selmer stability to obtain a rank algorithm | `(S)`, effective Selmer computations, and point enumeration | `ShaPrimaryStability` and `RankOracle` expose the contract; the arithmetic proof is external |
| Number-field classification theorem | Classifies finite systems in two variables over a number field | `(H)`, `(S)`, `(T)`, curve decomposition, conic branch, genus-one branch, and effective residue/unit procedures | `theorem53_conditional` compiles only from supplied `Theorem53Data`; its opaque `classify` field is a bridge and does not name or prove `(T)` |
| Pole reduction lemma | Converts coordinate membership into finitely many local integrality conditions | Effective models and finite bad-place set | Manuscript proof only |
| Genus-one integral-values proposition | Reduces genus-one integral points to effective `S`-unit equations | Effective `S`-unit theorem of Győry--Yu and the torsor-solubility branch | External solver contract in the paper; not implemented in Lean |
| Genus-zero integral-values proposition | Handles conics, split and nonsplit poles, norm-one unit groups | Effective conic solubility and unit-group algorithms | Manuscript proof only |
| Finite residue membership lemma | Characterizes a finitely generated subring by a finite joint residue condition | Effective lattice and finite quotient computation | Subring carrier is present in `FiniteGeneratedSubring`; residue algorithm remains external |
| Finitely generated subring theorem | Classifies systems over a finitely generated unital subring | `(H)`, `(T)`, effective `S`-unit, conic, and residue algorithms | `theorem72_conditional` compiles from `Theorem72Data`; it is an assembly contract, not a proof of those algorithms |
| Reduced finite-dimensional ring corollary | Decomposes a reduced finite-dimensional rational algebra into number-field factors | Effective algebra decomposition and joint residue filtering | Mathematical proof is in the manuscript; only the assembly contract is formalized |

## Scope of the Lean result

The compiled Lean theorems prove that a supplied, correct `Theorem43Data`, `Theorem53Data`, or
`Theorem72Data` produces the corresponding semantic output. They do not manufacture the data
fields from first principles. In particular:

- `theorem43_relative` composes supplied maps to the legacy bundled `HeightTorsorTask`;
- `OracleProducts.lean` separately represents the manuscript's `(Height,Torsor₁)` and
  `(Height,Rank)` targets, and certified variants replay supplied inverse laws;
- `theorem53_conditional` and `theorem72_conditional` accept supplied classification outputs and
  do not derive them from height, rank, or Selmer data;
- `RankOracle` does not decide the triviality of a genus-one torsor.

This separation is deliberate: the fields are the named external obligations of the paper, and
hiding them behind a project-specific axiom would make the formalization less auditable.

## Version and hash review status

- Repository baseline before the correction pass: `v0.1.0` at
  `9b8adaaa13242a343a7f41b1ddd393fe2ac0a20c`.
- Candidate version: `v0.2.0`; the pre-existing public tag and archive refer to an earlier snapshot.
- Final candidate PDF SHA-256 will be recorded in `reports/build-report.md` and `SHA256SUMS`
  after the complete clean remote build.
- Earlier `.1` and `.3` Lean checks used Lean 4.30.0 and Mathlib
  `c5ea00351c28e24afc9f0f84379aa41082b1188f`; they do not certify later manuscript/document edits.
- Historical PDF hashes in earlier reports refer to intermediate snapshots and are not used for
  this release.
