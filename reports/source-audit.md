# Public source audit

## Release tree

The v0.2.0 release tree contains:

- the manuscript source under `paper/`;
- 78 current number-field modules under `lean/HilbertTenth/`;
- 68 historical rational plane-curve modules under `lean/Plane/`;
- the pinned Lean toolchain and Mathlib manifest;
- public build, theorem, provenance, and formalization audits;
- citation and Zenodo metadata;
- the MIT license.

Private worker directories, dependency caches, generated object files, temporary snapshots, review
logs, credentials, and absolute workstation paths are excluded from the public tree.

## Source and statement fidelity

The paper's conditional statements are retained as conditional statements. The release does not
replace a proof obligation with an assumption in the source, and it does not present an interface
field as an implementation of the arithmetic algorithm it names. The Lean audit distinguishes:

1. definitions and generic lemmas proved in Lean;
2. supplied semantic contracts and bridge data;
3. paper-level hypotheses such as `(H)`, `(S)`, and `(T)`;
4. algorithmic and geometric steps that remain to be formalized.

## Namespace and dependency checks

The public Lean entry point imports only the declared project modules and the pinned Mathlib
revision. No source file depends on a private absolute path or a copied `.olean` tree. The
historical `Plane` archive is separate from the current number-field entry point.

## Excluded material

The following are intentionally excluded from the release snapshot:

- `work/` orchestration scratch;
- remote build caches and logs;
- editor backups and pre-fix snapshots;
- local input copies and internal review manifests;
- generated LaTeX intermediates and Lean object files.

The final file list and hashes are provided by `SHA256SUMS`.
