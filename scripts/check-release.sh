#!/usr/bin/env bash
set -Eeuo pipefail

ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)"
command -v python3 >/dev/null 2>&1 || { printf '%s\n' 'check-release: ERROR: python3 is required' >&2; exit 1; }

python3 - "$ROOT" <<'PY'
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

root = Path(sys.argv[1])
errors: list[str] = []
notes: list[str] = []

def read_text(path: str) -> str:
    try:
        return (root / path).read_text(encoding="utf-8")
    except OSError as exc:
        errors.append(f"cannot read {path}: {exc}")
        return ""

def git(*args: str) -> str:
    try:
        return subprocess.check_output(
            ["git", "-C", str(root), *args], stderr=subprocess.STDOUT, text=True
        )
    except (OSError, subprocess.CalledProcessError) as exc:
        errors.append(f"git {' '.join(args)} failed: {exc}")
        return ""

try:
    metadata = json.loads(read_text("metadata/zenodo.json"))
except json.JSONDecodeError as exc:
    metadata = {}
    errors.append(f"metadata/zenodo.json is invalid JSON: {exc}")
if not isinstance(metadata, dict):
    metadata = {}
    errors.append("metadata/zenodo.json must contain a JSON object")

cff = read_text("CITATION.cff")
release_notes = read_text("release-notes.md")
zenodo_status = read_text("zenodo-status.md")

metadata_version = metadata.get("version")
cff_match = re.search(r"(?m)^version:\s*['\"]?([^\s'\"]+)", cff)
release_match = re.search(r"(?m)^#\s+[^\n]*?\bv?(\d+\.\d+\.\d+)\b", release_notes)
if not isinstance(metadata_version, str) or not re.fullmatch(r"\d+\.\d+\.\d+", metadata_version):
    errors.append("metadata/zenodo.json must contain a semantic version")
else:
    if not cff_match or cff_match.group(1) != metadata_version:
        errors.append("CITATION.cff version does not match metadata/zenodo.json")
    if not release_match or release_match.group(1) != metadata_version:
        errors.append("release-notes.md heading does not match metadata/zenodo.json")
    expected_tag = f"https://github.com/GFRIEND-Eunha-Yuju/hilbert-tenth-number-fields/releases/tag/v{metadata_version}"
    related = metadata.get("related_identifiers", [])
    if not any(isinstance(item, dict) and item.get("identifier") == expected_tag
               for item in related):
        if "not confirmed" in zenodo_status.lower() or "pending" in release_notes.lower():
            notes.append("Zenodo metadata does not yet link to a verified GitHub release tag; publication is pending.")
        else:
            errors.append("Zenodo metadata does not link to the matching GitHub release tag")

pdf = root / "paper/main.pdf"
if not pdf.is_file() or pdf.stat().st_size == 0:
    errors.append("paper/main.pdf is missing or empty")

manifest: dict[str, str] = {}
for number, line in enumerate(read_text("SHA256SUMS").splitlines(), 1):
    if not line.strip():
        continue
    match = re.fullmatch(r"([0-9a-fA-F]{64})  (.+)", line)
    if not match:
        errors.append(f"SHA256SUMS line {number} has an invalid format")
        continue
    digest, rel = match.groups()
    rel = rel.removeprefix("./")
    if rel == "SHA256SUMS":
        errors.append("SHA256SUMS must not attempt to checksum itself")
    if rel in manifest:
        errors.append(f"SHA256SUMS contains a duplicate path: {rel}")
    manifest[rel] = digest.lower()
    target = root / rel
    if not target.is_file():
        errors.append(f"SHA256SUMS path is missing: {rel}")
    elif hashlib.sha256(target.read_bytes()).hexdigest() != digest.lower():
        errors.append(f"SHA256 mismatch: {rel}")

tracked_raw = git("ls-files", "-z")
tracked = {item for item in tracked_raw.split("\0") if item and item != "SHA256SUMS"}
for rel in sorted(tracked - manifest.keys()):
    errors.append(f"tracked release file is absent from SHA256SUMS: {rel}")
for rel in sorted(manifest.keys() - tracked):
    errors.append(f"SHA256SUMS path is not tracked by Git: {rel}")

status = git("status", "--porcelain=v1", "--untracked-files=all")
if status.strip():
    changed = [line[3:] for line in status.splitlines() if len(line) >= 4]
    preview = ", ".join(changed[:12])
    if len(changed) > 12:
        preview += f", ... ({len(changed)} paths total)"
    errors.append(f"Git worktree is not clean: {preview}")

if "not confirmed" in zenodo_status.lower() or "pending" in release_notes.lower():
    notes.append("Zenodo archival confirmation is pending; this local check does not publish or certify an external record.")

if errors:
    print(f"check-release: FAIL ({len(errors)} issue(s))")
    for item in errors:
        print(f"- {item}")
    for item in notes:
        print(f"NOTE: {item}")
    raise SystemExit(1)

print("check-release: PASS (metadata, tracked-file checksums, and clean worktree)")
for item in notes:
    print(f"NOTE: {item}")
PY
