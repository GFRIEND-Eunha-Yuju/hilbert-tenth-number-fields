# Hilbert's Tenth Problem in Two Variables — v0.2.0

**Publication status:** final candidate; the pre-existing public tag/deposit must be updated or superseded and read back before this version is designated a complete release.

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

The Lean source was built independently on two isolated remote workers, and the final manuscript
and documentation candidate was rebuilt from a clean remote project on **22 December 2026** with
Lean `4.30.0`, Mathlib revision
`c5ea00351c28e24afc9f0f84379aa41082b1188f`, and manifest hash
`9bb2bbe7188f46bcc2252db8e269553446a1b29f67078bca3ffc4d891a85abf3`.
Both `lake build HilbertTenth` and `lake env lean Main.lean` returned exit code `0` on all
three checks. The final candidate paper is 28 pages, 475,699 bytes, and has SHA-256
`a0923a27d38b9909f34db1f782027de08e71d3836181c98f4d37adcd5a5d5825`; tracked source hashes
are recorded in `SHA256SUMS` and `reports/build-report.md`; the generated source archive is verified
separately and uploaded as a release asset.

The result is a conditional relative classification, not an unconditional solution of binary
Hilbert's Tenth Problem.

## Archival links

A public `v0.2.0` tag and Zenodo deposit already exist for an earlier snapshot. The new candidate is not a complete archival release until the GitHub commit, tag, Release assets and Zenodo metadata/files have been synchronized and read back. Do not infer publication completion from this prepared release note.
