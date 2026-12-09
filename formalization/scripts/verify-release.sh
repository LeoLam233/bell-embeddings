#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# The independent semantic review must first populate this file with one
# `Containing.Module Fully.Qualified.Theorem` pair per accepted paper result.
roots="${1:-release-roots.txt}"
test -s "$roots" || { echo 'Missing reviewed root-theorem manifest; not a release.' >&2; exit 2; }
workdir="$(mktemp -d)"
trap 'rm -rf "$workdir"' EXIT
# Use a fresh results directory for each official run.
results="${2:-validation}"
mkdir -p "$results"
# Lexical preflight ignores comments/literal strings. Transitive standard-only
# audit and fresh kernel replay below are the actual acceptance boundary.
python3 scripts/proof-token-audit.py BellEmbeddings vendor > "$results/proof-token-audit.log"
cp "$roots" "$results/reviewed-roots.txt"
sha256sum lean-toolchain lake-manifest.json lakefile.toml > "$results/dependency-locks.sha256"
find BellEmbeddings vendor -type f -name '*.lean' -print0 | sort -z | xargs -0 sha256sum > "$results/proof-sources.sha256"
lean --version | tee "$results/lean-version.log"
lake build 2>&1 | tee "$results/lake-build.log"
mapfile -t declarations < <(awk '!/^ *($|#)/ {print $1 " " $2}' "$roots")
test "${#declarations[@]}" -gt 0
printf '%s\n' "${declarations[@]}" | awk '{print $1}' | sort -u > "$workdir/modules"
while read -r mod; do printf 'import %s\n' "$mod"; done < "$workdir/modules" > "$workdir/BellReviewedReleaseRoots.lean"
for decl in "${declarations[@]}"; do
  read -r mod theorem <<< "$decl"
  printf '#check %s\n#print axioms %s\n' "$theorem" "$theorem"
done >> "$workdir/BellReviewedReleaseRoots.lean"
printf '%s\n' '#print BellEmbeddings.PaperMain.FMS1_1_Cqa' '#check @BellEmbeddings.PaperMain.classification' >> "$workdir/BellReviewedReleaseRoots.lean"
cp "$workdir/BellReviewedReleaseRoots.lean" "$results/kernel-replay-input.lean"
lake env lean --root="$workdir" -o "$workdir/BellReviewedReleaseRoots.olean" "$workdir/BellReviewedReleaseRoots.lean" 2>&1 | tee "$results/axioms.log"
python3 - "$results/axioms.log" "${#declarations[@]}" <<'PY'
from pathlib import Path
import re, sys
s = Path(sys.argv[1]).read_text()
matches = re.findall(r"depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms", s)
assert len(matches) == int(sys.argv[2]), (len(matches), int(sys.argv[2]))
allowed = {"propext", "Classical.choice", "Quot.sound"}
for m in matches:
    found = {x.strip() for x in m.split(",") if x.strip()}
    assert found <= allowed, f"unexpected axioms: {found - allowed}"
PY
# A single fresh replay recursively checks the entire union of the reviewed
# root modules and dependencies without replaying common Mathlib modules twice.
lean_path="$(lake env printenv LEAN_PATH)"
{
  printf 'Fresh kernel replay of modules:\n'
  cat "$workdir/modules"
  LEAN_PATH="$workdir:$lean_path" leanchecker --fresh BellReviewedReleaseRoots || exit "$?"
  printf 'Fresh kernel replay passed for all reviewed root modules.\n'
} 2>&1 | tee "$results/kernel-replay.log"
sha256sum -c "$results/proof-sources.sha256" > "$results/source-recheck.log"
sha256sum -c "$results/dependency-locks.sha256" > "$results/dependency-recheck.log"
