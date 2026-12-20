# Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely Generated Subrings

This repository contains the revised manuscript and the accompanying Lean development for
**Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely Generated Subrings**.

- **Author:** Taoyu Zhu
- **Affiliation:** none was present in the source records, so no affiliation is supplied
- **Acknowledgement:** “The author thanks GFRIEND for the encouragement their music provided throughout this work.”
- **Neroli scientific-writing snapshot:** `30754386c9c58ad5e8f6fe9639bd3e38df348c15`
- **Release:** `v0.1.0`

## What the paper proves

The manuscript gives complete reduction proofs for the stated algorithm contracts and keeps the
external arithmetic inputs visible.

1. The relative result identifies the two-variable existence task with the positive-genus
   existence task and with the pair consisting of rank computation and effective height bounds:
   `D₂(K) ≡T D₂⁺(K) ≡T (Rank(K), Height(K))`.
2. Under `(H)` (effective height bounds) and `(S)` (the primary Selmer-stability input), every
   finite system of polynomial equations in two variables over a presented number field has a
   uniform classification algorithm.
3. Under `(H)` together with the effective `S`-unit theorem used in the manuscript, the same
   classification holds over finitely generated unital subrings of number fields.
4. The reduced finite-dimensional ring corollary is handled by decomposition into a product of
   number fields together with the joint finite-residue condition.

The paper also treats common zero loci in any number of ambient variables when the geometric
 dimension is at most one.

## Formalization status

The Lean development formally checks the semantic interfaces and the conditional assembly lemmas
used by the manuscript:

- `lean/HilbertTenth/Foundations.lean` defines number-field presentations, plane equations,
  solution sets, curve and height contracts, rank contracts, finite classifications,
  `ShaPrimaryStability`, and the three assembly theorems.
- `lean/Main.lean` runs `#print axioms` for the three assembly theorems.
- The project contains no project-specific `axiom`, `sorry`, or `admit`.
- The reported axioms are the standard Lean/Mathlib logical axioms
  `propext`, `Classical.choice`, and `Quot.sound`.

The external mathematics remains explicit input to the formalization. The repository does **not**
claim that it re-proves Faltings' theorem, effective curve decomposition, Selmer/descent, height
theorems, Tate--Shafarevich finiteness, or the effective `S`-unit solver inside Lean. The current
formalization is therefore a conditional, auditable formalization of the paper's contracts and
assembly proofs, rather than a claim that every deep arithmetic theorem has been rebuilt in
Mathlib.

The `lean/Plane/` directory is a separately audited historical rational plane-curve archive. It
is not imported by the current number-field entry point and is not evidence for arbitrary number
fields.

## Reproduce the build

The recorded release build was performed on `ZhangLabCQMU-3` with Lean 4.30.0 and the pinned
Mathlib revision in `lean/lakefile.toml`.

### Paper

From `paper/`, with TeX Live installed:

```bash
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

The release PDF is [paper/main.pdf](paper/main.pdf).

### Lean

From `lean/`, after obtaining the pinned Mathlib dependency:

```bash
lake build
```

The release checks were also run directly with the cached Mathlib library on the build host:

```bash
lean -R . -o HilbertTenth/Foundations.olean HilbertTenth/Foundations.lean
lean -R . -o Main.olean Main.lean
```

The exact commands, host details, hashes, and axiom output are recorded in
[reports/build-report.md](reports/build-report.md).

## Repository map

- `paper/` — LaTeX source, bibliography, and compiled manuscript
- `lean/HilbertTenth/` — current number-field formalization
- `lean/Plane/` — historical rational plane-curve archive, clearly separated from the current entry point
- `reports/` — theorem inventory, dependency graph, source audit, build report, formalization audit,
  independent review, and credits
- `metadata/` — Zenodo metadata prepared for archival upload
- `CITATION.cff` — citation metadata
- `SHA256SUMS` — release integrity manifest

## Citation

Please cite the repository using [CITATION.cff](CITATION.cff). The manuscript and the formalization
should be cited together when referring to the conditional results and their Lean contracts.
