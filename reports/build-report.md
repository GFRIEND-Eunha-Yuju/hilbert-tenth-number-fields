# Build and evidence report

**Final build date:** 21 December 2026 (CST)
**Build host:** `ZhangLabCQMU-3` (`172.16.47.3`)
**Remote project:** `/data1/home/zhuty/results/proof_remote/lab3/htnf-repair`

## Command and pinned environment

The final check used:

```bash
cd /data1/home/zhuty/results/proof_remote/lab3/htnf-repair
export PATH=/home/zhuty/.elan/toolchains/leanprover--lean4---v4.30.0/bin:$PATH
bash scripts/check-build.sh
```

The script checked Lean `4.30.0` and Mathlib revision
`c5ea00351c28e24afc9f0f84379aa41082b1188f`. The remote project retained the Mathlib checkout and
compiled artifacts on the data disk. The complete command log is retained at
`reports/check-build-v020.log` on the remote project.

## Results

- `latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex`: **PASS**.
- The final LaTeX log has no undefined citations or references. It records only layout notices such
  as overfull and underfull boxes.
- `lake build HilbertTenth`: **PASS**.
- `lake env lean Main.lean`: **PASS**.
- The three `#print axioms` outputs list `propext`, `Classical.choice`, and `Quot.sound` for the
  interface assembly theorems. This is an axiom report for the compiled Lean layer, not a proof of
  the external arithmetic contracts.

The final PDF is 28 pages, 475,147 bytes, and has SHA-256:

```text
cbf27a8cd90bf259c050b17e67d6630cefb07b7ab69a27b55a3cea5acdf392db  paper/main.pdf
```

The hash was recomputed after the final `.3` build and copied back to the release tree. Earlier
reports contain hashes for different intermediate snapshots; they are historical and do not
identify this release artifact.

## Scope of the evidence

This evidence certifies the reproducible paper build and the Lean interface/assembly build for the
source snapshot. It does not prove the external hypotheses `(H)`, `(S)`, `(T)`, effective curve
normalization, the labelled Selmer covering bridge, Mordell--Weil generation, genus-one torsor
solubility, or effective `S`-unit algorithms. Those are stated as assumptions or supplied bridge
contracts in the manuscript and the Lean source.
