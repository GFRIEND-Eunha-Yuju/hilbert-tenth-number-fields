# Hilbert's Tenth Problem in Two Variables — v0.2.0

This release revises the manuscript and Lean companion package with the corrected author block,
affiliations, acknowledgements, conditional scope, complete relative proofs, and a source-to-claim
evidence ledger.

## Manuscript changes

- The author is **Taoyu Zhu**.
- The affiliations are **Biomedical Pioneering Innovation Center (BIOPIC), Peking University** and
  **Ourproof**.
- The acknowledgements follow the prior same-author records: the Goldbach Open Conjecture Platform,
  the Zhihu AI4S Community, and GFRIEND music companionship.
- The abstract now describes the proof process: curve decomposition, genus-zero conics, the
  genus-one torsor/rank separation, fibre deletion, labelled 2-Selmer descent, finite Jacobian
  fibres, effective height bounds, unit equations and residue tests.
- The Introduction and proof sections state every external effectiveness contract and give the
  relative proofs under those contracts.

## Formalization boundary

The Lean development compiles semantic interfaces and assembly lemmas for the conditional result.
It does not formalize Faltings' theorem, effective high-genus height bounds, Selmer or Mordell--Weil
algorithms, the covering-to-`D₂⁺` bridge, general genus-one torsor solubility, or effective
`S`-unit procedures. The package keeps these obligations explicit rather than hiding them behind
unproved project axioms.

## Build evidence

The final package was built on `ZhangLabCQMU-3` (`172.16.47.3`) on 21 December 2026 with Lean
4.30.0 and Mathlib revision `c5ea00351c28e24afc9f0f84379aa41082b1188f`. The paper build and Lean
checks passed. The release PDF is 28 pages and has SHA-256
`cbf27a8cd90bf259c050b17e67d6630cefb07b7ab69a27b55a3cea5acdf392db`.

The result is a conditional relative classification, not an unconditional solution of binary
Hilbert's Tenth Problem.

## Archival links

The GitHub tag for this package is `v0.2.0`. The Zenodo record and DOI are recorded in
`zenodo-status.md` after external archival read-back.
