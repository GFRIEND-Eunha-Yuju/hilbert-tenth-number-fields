# Build and evidence report

**Final release date:** 22 December 2026 (CST)  
**Lean:** `4.30.0`  
**Mathlib:** `c5ea00351c28e24afc9f0f84379aa41082b1188f`  
**Lake manifest SHA-256:** `9bb2bbe7188f46bcc2252db8e269553446a1b29f67078bca3ffc4d891a85abf3`

## Frozen source

The Lean source snapshot was frozen before the independent fresh builds. The frozen source
manifest digest was
`b3e8d12d4a9851ca9dda943358ee4ebf78af68805fd9c7211462ebc1db67a372`.
The snapshot contained 78 modules under `lean/HilbertTenth/` and 68 modules under `lean/Plane/`.
The public repository contains the source files and the pinned dependency manifest, but not the
remote build caches or private worker paths.

## Independent fresh builds

Each worker used a clean project copy with dependencies provisioned from the pinned Mathlib
revision. The commands were:

```bash
lake build HilbertTenth
lake env lean Main.lean
```

| Worker | Lean library build | Main check | Completion time (CST) |
|---|---:|---:|---|
| isolated worker A | exit 0 | exit 0 | 2026-12-22 09:40:21 |
| isolated worker B | exit 0 | exit 0 | 2026-12-22 09:36:23 |

The first worker required a dependency-source synchronization because its system HTTPS helper
could not load a compatible `libffi` symbol. The retry used the already pinned dependency
sources and completed with exit code `0`; this was an environment repair, not a source change.

## Paper and Lean results

- The paper was rebuilt from `paper/main.tex` with `latexmk` and the resulting PDF is
  `paper/main.pdf`.
- `lake build HilbertTenth` passed on both independent workers.
- `lake env lean Main.lean` passed on both independent workers.
- The printed axiom lists for the assembly declarations contain `propext`, `Classical.choice`,
  and `Quot.sound`. This is an axiom report for the compiled interface layer; it does not prove
  the external arithmetic contracts.

The final PDF is 28 pages, 474,886 bytes, and has SHA-256 `d47446148c4bfc179a231d8be6932cf20a558616587b9f074f7c2adc9055dfcf`. The archive and
source hashes are in `SHA256SUMS` after the release tree is frozen. This report deliberately records no private machine names, usernames, IP addresses, or
absolute paths.

## Scope of the evidence

The build certifies compilation of the released Lean source and reproducibility of the manuscript
build. It does not prove the external hypotheses `(H)`, `(S)`, `(T)`, effective curve
normalization, the labelled Selmer covering bridge, Mordell--Weil generation, genus-one torsor
solubility, or effective `S`-unit algorithms. Those inputs remain explicit in the manuscript and
in the formalization audit.
