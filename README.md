# Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely Generated Subrings

This repository contains the manuscript and accompanying Lean development for
**Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely Generated Subrings**.

- **Author:** Taoyu Zhu
- **Affiliations:** Biomedical Pioneering Innovation Center (BIOPIC), Peking University; Ourproof
- **Acknowledgements:** The author thanks the contributors to the Goldbach Open Conjecture Platform and the Zhihu AI4S Community. On a personal note, the author is grateful to Sowon, Yerin, Eunha, Yuju, SinB and Umji of GFRIEND for eleven years of companionship through their music.
- **Neroli scientific-writing snapshot:** `30754386c9c58ad5e8f6fe9639bd3e38df348c15`
- **Release package:** `v0.2.0`

## Mathematical scope and conditions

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
The paper gives complete proofs relative to these explicitly named contracts.

## Formalization status

The Lean source records semantic interfaces and selected assembly lemmas. It does not constitute
a formal proof of the full manuscript or of the deep arithmetic inputs.

- `lean/HilbertTenth/Foundations.lean` defines `GenusOneCurveInput`,
  `GenusOneSolubilityOracle`, `HeightTorsorTask`, and `ShaPrimaryStability`. Torsor solubility
  is an explicit interface separate from the Jacobian rank interface.
- `theorem43_relative` composes the two `RelativeEquivalence` values supplied in
  `Theorem43Data`; it does not construct those reductions from arithmetic algorithms.
- `theorem53_conditional` and `theorem72_conditional` assemble outputs supplied through the
  `classify` and `subringBridge` fields. Those fields are bridge contracts, not implementations
  proved by these theorems.
- The current formalization does not prove effective descent, the labelled-covering-to-`D₂⁺`
  bridge, Mordell--Weil generation, height bounds, genus-one torsor solubility,
  Tate--Shafarevich finiteness, or effective `S`-unit procedures.

The semantic interface and assembly layer was checked on `ZhangLabCQMU-3` (`172.16.47.3`) on
21 December 2026. The check used Lean 4.30.0 and Mathlib revision
`c5ea00351c28e24afc9f0f84379aa41082b1188f`; see [reports/build-report.md](reports/build-report.md).
The printed axiom lists for the three assembly theorems contain `propext`, `Classical.choice`,
and `Quot.sound`. They describe the compiled interface layer and do not certify the external
arithmetic contracts.

The `lean/Plane/` directory is a separately maintained historical rational plane-curve archive.
It is not imported by the current number-field entry point and is not evidence for the arbitrary
number-field claims.

## Reproduce the build

With Lean 4.30.0, the pinned Mathlib checkout and TeX Live installed:

```bash
export PATH=/home/zhuty/.elan/toolchains/leanprover--lean4---v4.30.0/bin:$PATH
bash scripts/check-build.sh
```

The script checks the pinned toolchain and Mathlib revision, builds the paper, runs
`lake build HilbertTenth`, checks `lean/Main.lean`, and copies the resulting PDF to
`paper/main.pdf`. It does not install dependencies.

The manuscript source is [paper/main.tex](paper/main.tex). The exact source and evidence map is
in [reports/claim-evidence-ledger.md](reports/claim-evidence-ledger.md).

## Repository map

- `paper/` — LaTeX source and manuscript
- `lean/HilbertTenth/` — current number-field formalization source
- `lean/Plane/` — separate historical rational plane-curve archive
- `reports/` — theorem inventory, audits, build record, and provenance
- `metadata/` — Zenodo metadata
- `CITATION.cff` — citation metadata
- `SHA256SUMS` — integrity manifest for the tracked release snapshot

## Citation

Please cite the repository using [CITATION.cff](CITATION.cff). Describe the mathematical results as
conditional and distinguish the manuscript's proof obligations from the Lean interfaces and
assembly lemmas.
