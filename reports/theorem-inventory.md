# Theorem inventory

This inventory follows the revised manuscript in `paper/`. The status column distinguishes a
mathematical proof written in the manuscript from a Lean theorem that is actually compiled in the
release.

| Manuscript item | Role | Assumptions or external inputs | Lean status |
|---|---|---|---|
| Effective curve decomposition lemma | Decomposes a locally closed curve of geometric dimension at most one into finite exceptions and smooth projective geometrically integral pieces | Effective elimination, normalization, Galois descent, genus computation | Exposed as the `CurveInput`/bridge contract; the geometric algorithm is an external input |
| Local stability lemma | Turns finite local tests into clopen residue conditions with computable stable depth and certificates | Local models, compactness, Hensel lifting | Described in the manuscript; not re-proved as a general Mathlib library theorem |
| Fibre deletion lemma | Removes finitely many bad vertical fibres while staying in two variables | Effective coprime choice and explicit chart identities | Used in the manuscript proof; represented by the curve bridge rather than an executable Lean map |
| Height from existence proposition | Reduces effective height bounds to the positive-genus existence oracle | Faltings finiteness and effective curve presentation | Assembly dependency recorded by `HeightOracle`; deep theorem external |
| Rank from existence proposition | Reduces elliptic-curve rank to the positive-genus existence oracle via soluble Selmer classes | Effective descent, torsor models, elliptic-curve arithmetic | Rank is represented by `RankOracle`; the descent implementation is external |
| Effective generators from rank lemma | Produces Mordell--Weil generators from a rank value | Effective descent and height descent | Manuscript proof only; interface is visible in the rank/classification contracts |
| Genus-one classification proposition | Classifies rational points under finite local tests as finite cosets plus exclusions | Rank algorithm and local stability | Assembly dependency visible; no general executable coset solver is claimed |
| Relative equivalence theorem | `D₂(K) ≡T D₂⁺(K) ≡T (Rank(K), Height(K))` | Previous curve, height, rank, and genus-zero branches | `theorem43_relative` compiles as a contract assembly theorem |
| Dovetailed rank computation proposition | Uses primary Selmer stability to obtain a rank algorithm | `(S)`, effective Selmer computations, point enumeration | `ShaPrimaryStability` and `RankOracle` expose the contract; arithmetic proof is external |
| Number-field classification theorem | Classifies finite systems in two variables under `(H)+(S)` | `(H)`, `(S)`, curve decomposition, conic and genus-one branches | `theorem53_conditional` compiles from `Theorem53Data` |
| Pole reduction lemma | Converts coordinate membership into finitely many local integrality conditions | Effective models and finite bad-place set | Manuscript proof only |
| Genus-one integral-values proposition | Reduces genus-one integral points to effective `S`-unit equations | Effective `S`-unit theorem of Győry--Yu | External solver contract in the paper; not implemented in Lean |
| Genus-zero integral-values proposition | Handles conics, split and nonsplit poles, norm-one unit groups | Effective conic solubility and unit-group algorithms | Manuscript proof only |
| Finite residue membership lemma | Characterizes a finitely generated subring by a finite joint residue condition | Effective lattice and finite quotient computation | Subring carrier is present in `FiniteGeneratedSubring`; residue algorithm remains external |
| Finitely generated subring theorem | Classifies systems over a finitely generated unital subring under `(H)` and effective unit equations | `(H)`, `S`-unit, conic and residue algorithms | `theorem72_conditional` compiles from `Theorem72Data` |
| Reduced finite-dimensional ring corollary | Decomposes a reduced finite-dimensional rational algebra into number-field factors | Effective algebra decomposition and joint residue filtering | Mathematical proof is in the manuscript; only the assembly contract is formalized |

## Scope of the Lean result

The compiled Lean theorems prove that a supplied, correct `Theorem43Data`, `Theorem53Data`, or
`Theorem72Data` produces the corresponding semantic output. They do not manufacture the data
fields from first principles. This is deliberate: the fields are the named external obligations
of the paper, and hiding them behind a project-specific axiom would make the formalization less
auditable.
