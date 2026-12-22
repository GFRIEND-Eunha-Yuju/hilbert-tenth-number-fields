# Lean version compatibility and formalization status

**Release date:** 22 December 2026  
**Pinned Lean:** `leanprover/lean4:v4.30.0`  
**Pinned Mathlib:** `c5ea00351c28e24afc9f0f84379aa41082b1188f`

## Compatibility result

The released source was checked against one locked Lean/Mathlib combination. Two independent
fresh builds completed with `lake build HilbertTenth` and `lake env lean Main.lean` both returning
exit code `0`. The resolved Lake manifest hash is
`9bb2bbe7188f46bcc2252db8e269553446a1b29f67078bca3ffc4d891a85abf3`.

The release does not mix precompiled `.olean` files from another Lean version. Build artifacts are
not included in the public tree; readers must provision the pinned dependency revision before
running `scripts/check-build.sh`.

## Formalization closure status

The build is closed as a reproducible package release. The mathematical formalization is not
closed as a machine-checked proof of the full paper. The current source still exposes explicit
contracts for effective geometry, height, Selmer/rank, torsor solubility, unit equations, residue
procedures, and bridge construction. The formalization audit lists each obligation and the exact
Lean declaration boundary.

In particular, a successful compilation does not turn `classify`, `subringBridge`, or the
relative-equivalence maps into constructed arithmetic algorithms. The release therefore uses
“complete release package” to mean that the source, build evidence, metadata, checksums, GitHub
record, and Zenodo record are all closed; it does not claim an unconditional solution of binary
Hilbert's Tenth Problem.

## Nero framework

The manuscript and release audit follow the Neroli scientific-writing snapshot recorded in
`reports/credits.md`. The public package records the formalization boundary rather than claiming
that a separate Nero-Lean library has been imported or that every paper-level obligation has been
formalized.
