#!/usr/bin/env bash
set -Eeuo pipefail

ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)"
fail() { printf 'check-build: ERROR: %s\n' "$*" >&2; exit 1; }
need() { command -v "$1" >/dev/null 2>&1 || fail "required command not found: $1"; }

need latexmk
need lake
need lean

expected_toolchain="$(tr -d '[:space:]' < "$ROOT/lean/lean-toolchain")"
[[ "$expected_toolchain" == leanprover/lean4:v* ]] || fail "unexpected lean/lean-toolchain value: $expected_toolchain"
expected_version="${expected_toolchain##*:v}"
actual_version="$(cd "$ROOT/lean" && lean --version 2>&1)" || fail "could not read the pinned Lean version"
[[ "$actual_version" == *"version $expected_version"* ]] || \
  fail "Lean toolchain mismatch: expected $expected_version; got: $actual_version"

mathlib_dir="$ROOT/lean/.lake/packages/mathlib"
mathlib_olean="$mathlib_dir/.lake/build/lib/lean/Mathlib.olean"
[[ -d "$mathlib_dir/.git" ]] || fail "pinned Mathlib checkout is missing at $mathlib_dir; provision dependencies before checking"
[[ -s "$mathlib_olean" ]] || fail "compiled Mathlib artifact is missing at $mathlib_olean; provision dependencies before checking"
mathlib_pin="$(grep -Eo 'rev[[:space:]]*=[[:space:]]*"[0-9a-f]{40}"' "$ROOT/lean/lakefile.toml" | head -1 | cut -d '"' -f 2)"
[[ -n "$mathlib_pin" ]] || fail "could not read the Mathlib revision pin from lean/lakefile.toml"
mathlib_rev="$(git -C "$mathlib_dir" rev-parse HEAD 2>/dev/null)" || fail "Mathlib checkout is not a readable Git repository"
[[ "$mathlib_rev" == "$mathlib_pin" ]] || \
  fail "Mathlib revision mismatch: expected $mathlib_pin; got $mathlib_rev"

printf 'Lean: %s\nMathlib: %s\n' "$actual_version" "$mathlib_rev"
printf '%s\n' 'Building paper (output: paper/build/main.pdf)...'
(cd "$ROOT/paper" && latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex)
[[ -s "$ROOT/paper/build/main.pdf" ]] || fail "latexmk returned successfully but paper/build/main.pdf is missing or empty"
cp "$ROOT/paper/build/main.pdf" "$ROOT/paper/main.pdf"
printf '%s\n' 'Building Lean library and checking Main.lean...'
(
  cd "$ROOT/lean"
  lake build HilbertTenth
  lake env lean Main.lean
)
printf '%s\n' 'check-build: PASS'
