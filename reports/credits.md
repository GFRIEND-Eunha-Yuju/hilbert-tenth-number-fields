# Credits and provenance

## Author metadata

- Author: **Taoyu Zhu**
- Affiliations: **Biomedical Pioneering Innovation Center (BIOPIC), Peking University; Ourproof**
- The same-author Zenodo records [25440327](https://zenodo.org/records/25440327) and
  [25438833](https://zenodo.org/records/25438833) list the author with both affiliations. The
  public baseline for this project, [25458332](https://zenodo.org/records/25458332), lists the
  author but has no affiliation entries. The field-level comparison and its limits are recorded in
  `reports/author-affiliation-audit-hypatia.md`; in particular, those records do not establish the
  legal or institutional status of “Ourproof.”
- Acknowledgements, matching the prior same-author records: **The author thanks the contributors
  to the Goldbach Open Conjecture Platform and the Zhihu AI4S Community. On a personal note, the
author is grateful to Sowon, Yerin, Eunha, Yuju, SinB and Umji of GFRIEND for eleven years of
  companionship through their music.** The baseline Zenodo record for this project did not contain
  this acknowledgement, and no update to that record is claimed here.

## Writing framework

The manuscript was revised using the local checkout of
[`nero-17/neroli-scientific-writing`](https://github.com/Nero-17/neroli-scientific-writing) at
commit `30754386c9c58ad5e8f6fe9639bd3e38df348c15`. The paper uses its scientific-writing and
formalization guidance; the Lean development remains limited to the interfaces and assembly
contracts described in `README.md`.

## Computational assistance

OpenAI ChatGPT and collaborating Codex agents assisted with source auditing, proof exposition,
Lean interface design, build checks, and release packaging. Twenty parallel audit agents were used
for the initial mathematical, formalization, provenance, and release review. Their role was
assistance and cross-checking; the mathematical and formalization boundaries are stated in
`README.md` and `reports/formalization-audit.md`.

The recorded four-machine execution was:

- **lab3 / `.3`** (`ZhangLabCQMU-3`, `172.16.47.3`): primary Lean and paper build records.
- **lab1 / `.1`** (`ZhangLabCQMU`, `172.16.47.1`): independent check and audit pass.
- **simis20** and **simis21**: queues were inactive during preflight; neither was used for a build.

No claim is made that all four machines completed the build. Lean and Mathlib artifacts were kept
on the active remote hosts; the Mac was used for orchestration and document editing.

## Source provenance

- Input PDF: `/Users/joshua/Downloads/Hilbert-Tenth-Number-Fields.pdf`
- Input PDF SHA-256: `eeae25f8e3c33c3b3ccfe61a5ee8cbd4291a74c9e37516b50a597fabbdcdae73`
- Neroli scientific-writing commit: `30754386c9c58ad5e8f6fe9639bd3e38df348c15`
- Affiliation and acknowledgement comparison: `reports/author-affiliation-audit-hypatia.md`

## Version and hash review status

- GitHub baseline before the correction pass: `v0.1.0` at
  `9b8adaaa13242a343a7f41b1ddd393fe2ac0a20c`.
- Corrected package version: **`0.2.0`**.
- Final release PDF SHA-256:
  `cbf27a8cd90bf259c050b17e67d6630cefb07b7ab69a27b55a3cea5acdf392db`.
- Final build: `ZhangLabCQMU-3` (`172.16.47.3`), Lean 4.30.0, Mathlib
  `c5ea00351c28e24afc9f0f84379aa41082b1188f`; paper and Lean checks passed.
- The two earlier revised-PDF hashes remain historical records for intermediate snapshots and are
  not the release hash.
