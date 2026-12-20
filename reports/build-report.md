# Build report

Date: **20 December 2026**.

## Paper build

Host: `ZhangLabCQMU-3` (`172.16.47.3`)

```text
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

The final build completed without undefined citations, undefined references, or multiply defined
labels. The compiled PDF is `paper/main.pdf` with SHA-256:

```text
cd57d72b0b9c64780e5c8ede6a72589f7678aa17b6fd2572cf65dd796c8c574f
```

The aggregate `latexmk` log is preserved as `reports/build-paper-3.log`; the final TeX pass is preserved as `reports/build-main-3.log`. The final pass has no undefined citations or references; it only reports ordinary underfull-box layout notices.

## Lean build

Pinned files:

```text
lean/lean-toolchain: leanprover/lean4:v4.30.0
lean/lakefile.toml: mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f
```

The final direct checks were:

```text
lean -R . -o HilbertTenth/Foundations.olean HilbertTenth/Foundations.lean
lean -R . -o Main.olean Main.lean
```

Both commands succeeded on `.3` using the cached Mathlib library. The axiom output is preserved in:

- `reports/foundations-v430-final.log`
- `reports/main-v430-final.log`
- `reports/build-main-3.log`

The output lists only `propext`, `Classical.choice`, and `Quot.sound` for the three assembly
theorems.

## Independent review host

The final tree was copied to `.1` (`ZhangLabCQMU`) for an independent static review. That review
checks file hashes, PDF metadata/text, author and acknowledgement fields, assumptions `(H)` and
`(S)`, citations, and forbidden placeholders. Its output is preserved as
`reports/review-1.log`.
