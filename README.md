# Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely Generated Subrings

This repository contains the manuscript and Lean companion development for
**Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely Generated Subrings**.

- **Author:** Taoyu Zhu
- **Affiliations:** Biomedical Pioneering Innovation Center (BIOPIC), Peking University; Ourproof
- **Acknowledgements:** The author thanks the contributors to the Goldbach Open Conjecture Platform and the Zhihu AI4S Community. On a personal note, the author is grateful to Sowon, Yerin, Eunha, Yuju, SinB and Umji of GFRIEND for eleven years of companionship through their music.
- **Writing framework:** Neroli scientific-writing snapshot `30754386c9c58ad5e8f6fe9639bd3e38df348c15`
- **Version target:** `v0.2.0` (the already-public GitHub tag and Zenodo deposit require synchronized final read-back before this candidate can be called the complete release).

## Mathematical scope

The manuscript gives a conditional relative reduction and classification for polynomial
 equations in two variables over presented number fields and finitely generated subrings.
It is not an unconditional solution of Hilbert's Tenth Problem over arbitrary number fields.
The proof decomposes a plane zero locus into finite exceptional sets and smooth projective
curves, treats genus zero by conic arithmetic, keeps genus-one torsor solubility separate from
Jacobian rank, and enumerates higher-genus points under an effective height contract.

For a genus-one curve, rational-point solubility is a torsor question. The rank of its Jacobian
alone does not decide whether the torsor has a rational point. The proposed recovery of Jacobian
rank from `D₂⁺` uses labelled 2-Selmer classes and requires an effective conversion from the
covering models to admissible `D₂⁺` queries, including the finite projective complement.

The classification statements are conditional on the effective inputs stated in the manuscript,
including effective height bounds `(H)`, primary Selmer stability `(S)`, genus-one torsor
solubility `(T)`, curve decomposition and normalization, Mordell--Weil and finite-fibre
procedures, conic arithmetic, effective `S`-unit procedures, and finite residue computations.
The paper proves the stated reductions relative to these named contracts.

## Formalization status

The Lean source records semantic interfaces, certified finite components, and selected assembly
lemmas. It does not constitute a machine-checked proof of the full manuscript or of the deep
arithmetic inputs.

- `lean/HilbertTenth/Foundations.lean` defines `GenusOneCurveInput`,
  `GenusOneSolubilityOracle`, the legacy bundled `HeightTorsorTask`, and `ShaPrimaryStability`.
  Torsor solubility is an explicit interface separate from the Jacobian rank interface.
- `lean/HilbertTenth/OracleProducts.lean` defines the two separate Theorem 4.3 products,
  `HeightTorsorProduct` and `HeightRankProduct`, together with their assembly lemmas. The
  certified variants in `CertifiedContracts.lean` add inverse laws to the supplied maps.
- `theorem43_relative` composes plain `RelativeEquivalence` values supplied in
  `Theorem43Data`; the certified product lemmas compose supplied maps with inverse-law
  certificates. None of these declarations constructs the arithmetic reductions or their
  oracle-call and termination semantics.
- `theorem53_conditional` and `theorem72_conditional` assemble outputs supplied through the
  `classify` and `subringBridge` fields. Those fields are bridge contracts, not implementations
  proved by these theorems.
- The current formalization does not prove effective descent, the labelled-covering-to-`D₂⁺`
  bridge, Mordell--Weil generation, general height bounds, genus-one torsor solubility,
  Tate--Shafarevich finiteness, or effective `S`-unit procedures.

The top-level `lean/HilbertTenth.lean` aggregate imports both the current number-field modules
and the `lean/Plane/` archive. The `Plane` declarations remain historical rational
plane-curve material; they are not part of the number-field bridge and are not evidence for
arbitrary number-field claims.

## Fresh-build evidence

The Lean source snapshot previously passed independent checks on `.1` and `.3` with Lean
`4.30.0` and Mathlib revision `c5ea00351c28e24afc9f0f84379aa41082b1188f`. The final manuscript,
documentation, and generated release files are rebuilt separately from a clean remote project copy;
see [reports/build-report.md](reports/build-report.md) for the final candidate evidence and
[reports/formalization-audit.md](reports/formalization-audit.md) for the proof-status audit. The
resolved dependency manifest SHA-256 is
`9bb2bbe7188f46bcc2252db8e269553446a1b29f67078bca3ffc4d891a85abf3`.

The printed axiom lists for the assembly theorems contain `propext`, `Classical.choice`, and
`Quot.sound`. They describe the compiled interface layer and do not certify the external
arithmetic contracts.

## Reproduce the build

Provision Lean `4.30.0`, the pinned Mathlib checkout, and TeX Live. Set `PATH` so that `lean`,
`lake`, and `latexmk` resolve to that environment, then run:

```bash
export PATH="$LEAN430_BIN:$PATH"
bash scripts/check-build.sh
```

`LEAN430_BIN` is a local variable naming the directory that contains the pinned Lean binaries;
its value is intentionally environment-specific. The script checks the toolchain and Mathlib
revision, builds the paper, runs `lake build HilbertTenth`, checks `lean/Main.lean`, and copies
the resulting PDF to `paper/main.pdf`. It does not install or silently re-resolve dependencies.

For the release snapshot, verify the integrity manifest with:

```bash
sha256sum -c SHA256SUMS
bash scripts/check-release.sh
```

The second command is the final clean-tree gate used before publication. It checks metadata,
tracked-file coverage, and every listed SHA-256 value. A tarball is excluded from the tracked-file
manifest and is verified separately against its archive checksum.

## Repository map

- `paper/` — LaTeX source and manuscript
- `lean/HilbertTenth/` — current number-field formalization source
- `lean/Plane/` — separate historical rational plane-curve archive
- `reports/` — theorem inventory, audits, build record, and provenance
- `metadata/` — Zenodo metadata
- `CITATION.cff` — citation metadata
- `SHA256SUMS` — integrity manifest for the tracked release snapshot
- `docs/ERRATA-AND-DEVIATIONS.md` — verified deviations and formalization limits

## Citation and license

Please cite the repository using [CITATION.cff](CITATION.cff). Describe the mathematical results as
conditional and distinguish the manuscript's proof obligations from the Lean interfaces and
assembly lemmas. The repository code is released under the MIT License; see [LICENSE](LICENSE).
