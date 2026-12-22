# Hilbert's Tenth Problem in Two Variables — v0.2.0

This release revises the manuscript and Lean companion package with the corrected author block,
affiliations, acknowledgements, proof-process abstract, expanded background introduction,
conditional scope, relative proofs, and a source-to-claim evidence ledger.

## Manuscript changes

- The author is **Taoyu Zhu**.
- The affiliations are **Biomedical Pioneering Innovation Center (BIOPIC), Peking University** and
  **Ourproof**.
- The acknowledgements follow the prior same-author records: the Goldbach Open Conjecture Platform,
  the Zhihu AI4S Community, and GFRIEND music companionship.
- The abstract now describes the proof process: curve decomposition, genus-zero conics, the
  genus-one torsor/rank separation, fibre deletion, labelled 2-Selmer descent, finite Jacobian
  fibres, effective height bounds, unit equations and residue tests.
- The Introduction gives the Hilbert Tenth background, explains the distinction between existence
  and classification, and states the torsor/rank separation before the main reductions.
- The formalization section records the current Lean declarations and the fresh-build evidence.

## Formalization boundary

The Lean development compiles semantic interfaces, certified finite components, and assembly lemmas
for the conditional result. It does not formalize Faltings' theorem, effective high-genus height
bounds, Selmer or Mordell--Weil algorithms, the covering-to-`D₂⁺` bridge, general genus-one torsor
solubility, or effective `S`-unit procedures. The package keeps these obligations explicit rather
than hiding them behind unproved project axioms.

## Build evidence

The release source was frozen and built independently on two isolated remote workers on
**22 December 2026** with Lean `4.30.0`, Mathlib revision
`c5ea00351c28e24afc9f0f84379aa41082b1188f`, and manifest hash
`9bb2bbe7188f46bcc2252db8e269553446a1b29f67078bca3ffc4d891a85abf3`.
Both `lake build HilbertTenth` and `lake env lean Main.lean` returned exit code `0`.
The final paper is 28 pages, 474,886 bytes, and has SHA-256 `d47446148c4bfc179a231d8be6932cf20a558616587b9f074f7c2adc9055dfcf`; the archive and
source hashes are recorded in `SHA256SUMS` and `reports/build-report.md`.

The result is a conditional relative classification, not an unconditional solution of binary
Hilbert's Tenth Problem.

## Archival links

The GitHub tag for this package is `v0.2.0`. The Zenodo record, DOI, deposited filenames, and
file hashes are recorded in `zenodo-status.md` after external archival read-back.
