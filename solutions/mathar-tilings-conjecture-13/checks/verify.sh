#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../lean"
logs=$(mktemp -d "${TMPDIR:-/tmp}/mathar13.XXXXXXXX")
echo "Export and audit directory: $logs"
lean --version
lake build
lake env lean -DwarningAsError=true Main.lean | tee "$logs/audit.txt"
grep -Fq "'Mathar.conjecture13' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.txt"
lake env leanchecker -v Main
lake env leanexport Main -- Mathar.conjecture13 > "$logs/proof.ndjson"
python3 ../checks/inspect_export.py "$logs/proof.ndjson"
lake env lean4lean --import "$logs/proof.ndjson"
echo "All checks passed"
