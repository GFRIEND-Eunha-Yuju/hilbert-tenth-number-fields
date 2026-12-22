# v0.2.0 public path index

This index uses repository-relative paths so that the release remains portable across machines.

## Manuscript

- `paper/main.tex` — manuscript entry point
- `paper/main.pdf` — compiled manuscript
- `paper/sections/` — introduction, proof sections, and formalization boundary
- `paper/references.bib` — bibliography

## Lean

- `lean/lean-toolchain` — Lean `4.30.0` pin
- `lean/lakefile.toml` — project and Mathlib revision pin
- `lean/lake-manifest.json` — resolved dependency manifest
- `lean/HilbertTenth/` — 78 current number-field modules
- `lean/Plane/` — 68 historical rational plane-curve modules
- `lean/Main.lean` — release build and axiom-audit entry point

## Reports and metadata

- `reports/build-report.md` — fresh-build evidence
- `reports/formalization-audit.md` — formalization boundary and outstanding obligations
- `reports/claim-evidence-ledger.md` — claim-to-evidence map
- `reports/theorem-inventory.md` — theorem inventory
- `reports/dependency-graph.md` — dependency graph
- `reports/source-audit.md` — public source scrub and fidelity audit
- `reports/version-compatibility-and-closure-status.md` — version compatibility record
- `reports/credits.md` — authorship and provenance
- `metadata/zenodo.json` — archival metadata
- `SHA256SUMS` — release integrity manifest

Private worker paths and connection details are intentionally kept outside this public index.
