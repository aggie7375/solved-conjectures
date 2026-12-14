#!/usr/bin/env bash
# Run from the extracted project. Requires Lean, Lake, Mathlib, Python 3,
# leanchecker, leanexport and lean4lean. No model calls.
set -euo pipefail
cd "$(dirname "$0")/../lean"
logdir=$(mktemp -d "${TMPDIR:-/tmp}/merta216.XXXXXXXX")
echo "Run logs and kernel export in $logdir"
lean --version
lake build > "$logdir/build.txt" 2>&1 || { cat "$logdir/build.txt"; exit 1; }
tail -1 "$logdir/build.txt"
for src in Statement216 Merta Residue Block Density Runs Verification216 Audit216; do
  lake env lean -DwarningAsError=true "$src.lean" > "$logdir/$src.txt" 2>&1 || {
    cat "$logdir/$src.txt"; exit 1;
  }
  echo "$src.lean passed with warnings treated as errors"
done
cat "$logdir/Audit216.txt"
grep -Fq "'merta_conjecture_2_16' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logdir/Audit216.txt"
lake env leanchecker -v Statement216 Merta Residue Block Density Runs Verification216
lake env leanexport Verification216 -- merta_conjecture_2_16 > "$logdir/proof.ndjson"
python3 ../checks/inspect_export.py "$logdir/proof.ndjson"
lake env lean4lean --import "$logdir/proof.ndjson"
echo "All checks passed"
