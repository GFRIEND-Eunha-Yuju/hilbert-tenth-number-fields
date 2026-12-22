# Build and evidence report

**Candidate build date:** 22 December 2026 (CST)
**Lean:** `4.30.0`  
**Mathlib:** `c5ea00351c28e24afc9f0f84379aa41082b1188f`  
**Lake manifest SHA-256:** `9bb2bbe7188f46bcc2252db8e269553446a1b29f67078bca3ffc4d891a85abf3`

## Frozen source

The Lean source snapshot was frozen before two independent Lean fresh builds. After the README,
formalization section, audit tables, release notes and metadata were corrected, the final release
candidate was copied into a new isolated project directory and built again on `.3`. That project
had no project-local Lean build artifacts or LaTeX output directory at start. It used Lean 4.30.0,
the pinned Mathlib checkout, and the already provisioned Mathlib cache from the matching pinned
revision; the project modules and manuscript were rebuilt from the clean candidate tree. The candidate contains 78 modules
under `lean/HilbertTenth/` and 68 under `lean/Plane/`. Dependency source/cache files remain on the
remote data volume and are not in the public package.

## Independent fresh builds

The two earlier workers used clean project copies with dependencies provisioned from the pinned
Mathlib revision. The clean final candidate used the documented release checker, which runs these
commands after verifying the toolchain and Mathlib pin:

```bash
bash scripts/check-build.sh
```

| Worker | Paper build | Lean library build | Main check | Completion time (CST) |
|---|---:|---:|---:|---|
| `.1` isolated Lean build | not run | exit 0 | exit 0 | 2026-12-22 09:40:21 |
| `.3` isolated Lean build | not run | exit 0 | exit 0 | 2026-12-22 09:36:23 |
| `.3` final candidate clean project | exit 0 | exit 0 | exit 0 | 2026-12-22 12:36:42 |

The first worker required a dependency-source synchronization because its system HTTPS helper
could not load a compatible `libffi` symbol. The retry used the already pinned dependency
sources and completed with exit code `0`; this was an environment repair, not a source change.

## Paper and Lean results

- The final candidate paper was rebuilt from `paper/main.tex` with `latexmk` in the clean `.3`
  project, and its PDF was copied back to `paper/main.pdf`.
- `lake build HilbertTenth` and `lake env lean Main.lean` passed on `.1`, `.3`, and the clean
  final-candidate project on `.3`.
- The printed axiom lists for the assembly declarations contain `propext`, `Classical.choice`,
  and `Quot.sound`. This is an axiom report for the compiled interface layer; it does not prove
  the external arithmetic contracts.

The final candidate PDF is 28 pages and 475,699 bytes, with SHA-256
`a0923a27d38b9909f34db1f782027de08e71d3836181c98f4d37adcd5a5d5825`. The final clean-build log
SHA-256 is `0a582df0d395ed7e15310842ec7ac1ddd944f4d80b00671455c9e3c22b11d2c4`; the full log and
build products remain on the `.3` data volume under `results/releases/htnf-v0.2.0-fresh-final-20261222-r3/`. The archive and source hashes are regenerated
from this final tree after release metadata is frozen.

## Scope of the evidence

The clean-candidate build certifies compilation of the final Lean source and reproducibility of the final manuscript build. GitHub and Zenodo publication are separate read-back gates recorded in `zenodo-status.md`. It does not prove the external hypotheses `(H)`, `(S)`, `(T)`, effective curve
normalization, the labelled Selmer covering bridge, Mordell--Weil generation, genus-one torsor
solubility, or effective `S`-unit algorithms. Those inputs remain explicit in the manuscript and
in the formalization audit.
