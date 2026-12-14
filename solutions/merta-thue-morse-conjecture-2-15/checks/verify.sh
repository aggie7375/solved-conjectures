#!/usr/bin/env bash
# Run from the solution directory with Bash, Python 3, Lean and Mathlib,
# leanchecker, leanexport and lean4lean.
set -euo pipefail
cd "$(dirname "$0")/../lean"
logdir=$(mktemp -d "${TMPDIR:-/tmp}/merta215.XXXXXXXX")
echo "Run logs and kernel export in $logdir"
lean --version
lake build > "$logdir/build.txt" 2>&1 || { cat "$logdir/build.txt"; exit 1; }
tail -1 "$logdir/build.txt"
for src in Statement Merta Verification Audit; do
  lake env lean -DwarningAsError=true "$src.lean" > "$logdir/$src.txt" 2>&1 || {
    cat "$logdir/$src.txt"; exit 1;
  }
  echo "$src.lean passed with warnings treated as errors"
done
cat "$logdir/Audit.txt"
grep -Fq "'merta_conjecture_2_15' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logdir/Audit.txt"
lake env leanchecker -v Statement Merta Verification
lake env leanexport Verification -- merta_conjecture_2_15 > "$logdir/proof.ndjson"
python3 ../checks/inspect_export.py "$logdir/proof.ndjson"
lake env lean4lean --import "$logdir/proof.ndjson"
echo "All checks passed"
