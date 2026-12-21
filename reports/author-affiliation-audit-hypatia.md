# Author, affiliation, and acknowledgements audit

**Audit date:** 2026-12-21
**Repository:** `GFRIEND-Eunha-Yuju/hilbert-tenth-number-fields` (origin remote)
**Scope:** Read-only comparison of the checked-out manuscript and metadata with public records 25440327, 25438833, and 25458332. This report is the only file created for this audit. Existing working-tree edits were present and were not changed by the audit.

## Findings

| Public record | Work; issued/version | Public creator metadata | Public acknowledgements |
|---|---|---|---|
| [25440327](https://zenodo.org/records/25440327), DOI [10.5281/zenodo.25440327](https://doi.org/10.5281/zenodo.25440327) | *Rank parity from the central order of an elliptic L-function*; 2026-12-20; version not supplied | `Zhu, Taoyu`; BIOPIC, Peking University; Ourproof | Goldbach Open Conjecture Platform contributors; Zhihu AI4S Community; Sowon, Yerin, Eunha, Yuju, SinB, and Umji of GFRIEND, with the eleven-years-of-companionship wording. |
| [25438833](https://zenodo.org/records/25438833), DOI [10.5281/zenodo.25438833](https://doi.org/10.5281/zenodo.25438833) | *The Alter–Curtz–Kubota conjecture from the BSD rank formula*; 2026-12-20; version `30a162b45e59` | `Zhu, Taoyu`; BIOPIC, Peking University; Ourproof | Same acknowledgement wording and named groups as 25440327. |
| [25458332](https://zenodo.org/records/25458332), DOI [10.5281/zenodo.25458332](https://doi.org/10.5281/zenodo.25458332) | *Hilbert’s Tenth Problem in Two Variables: Number Fields and Finitely Generated Subrings*; software; 2026-12-20; version `0.1.0` | `Zhu, Taoyu`; affiliation array empty | Record description contains no acknowledgements. |

The first two records’ `IsSupplementedBy` links point to the corresponding public code repositories. Their pinned manuscript sources independently confirm the printed author block: Taoyu Zhu with superscripts for “Biomedical Pioneering Innovation Center (BIOPIC), Peking University” and “Ourproof.” They also contain the matching acknowledgements: [elliptic-rank-parity `main.tex`, lines 35–39 and 215](https://github.com/GFRIEND-Eunha-Yuju/elliptic-rank-parity/blob/f4e0f38061dde4d7ec694dcaabacb4d40e2457e3/main.tex#L35-L39); [alter-curtz-kubota `Paper/main.tex`, lines 30–34 and 222–223](https://github.com/GFRIEND-Eunha-Yuju/alter-curtz-kubota/blob/30a162b45e59f90679ffdb3dab4e99618f211e90/Paper/main.tex#L30-L34).

In this checkout’s **current working tree**, `paper/main.tex:63–67` names Taoyu Zhu and prints both BIOPIC and Ourproof; `paper/sections/discussion.tex:11–12` has the matching full acknowledgement. `CITATION.cff` currently lists only BIOPIC. These are local, uncommitted edits, not evidence that Zenodo 25458332 was updated. `zenodo-status.md` itself says the proposed `v0.2.0` archival confirmation is pending. The committed `HEAD` (`9b8adaaa13242a343a7f41b1ddd393fe2ac0a20c`) predates those edits and has the single author line and GFRIEND-only acknowledgement in `paper/main.tex`.

## Limits of verification

- `Taoyu Zhu` is the creator name shared by all three public records. The Zenodo creator metadata gives no name identifier, so it does **not** independently establish that this person controls or is the GitHub account `zhutaoyu`.
- The prior records establish that “Ourproof” was entered as a second affiliation. They do not describe its legal or institutional status.
- The public `0.1.0` H10 record does not itself contain the BIOPIC affiliation or the longer acknowledgement. Those details are supported as the intended correction by the two prior records and the current local draft; no updated Zenodo deposit is verified here.

## Exact public metadata sources

The field-level values above were read from the public DataCite DOI API records (Zenodo DOIs): [25440327](https://api.datacite.org/dois/10.5281/zenodo.25440327), [25438833](https://api.datacite.org/dois/10.5281/zenodo.25438833), and [25458332](https://api.datacite.org/dois/10.5281/zenodo.25458332). The manuscript-level checks use the pinned GitHub source references above. Local-file line references are from this checkout at audit time.
