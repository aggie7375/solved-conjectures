#!/bin/sh
set -eu
cd "$(dirname "$0")/../lean"
lean --version
shasum -a 256 Worley.lean Cells.lean Audit.lean Examples.lean
lake build
for src in Worley.lean Cells.lean Audit.lean Examples.lean; do
  echo "Checking $src with warnings as errors"
  lake env lean -DwarningAsError=true "$src"
done
for mod in Worley Cells; do
  lake env leanchecker -v "$mod"
  echo "Module replay passed for $mod"
done
for mod in Worley Cells; do
  lake env leanchecker --fresh -v "$mod"
  echo "Fresh kernel replay passed for $mod"
done
echo 'Checking unbounded-neighbor degrees and frozen tails through width 10'
python3 -B ../checks/Worley-referee-check.py
echo 'Checking truncated rooted tree signatures through size 60'
python3 -B ../checks/check_worley.py
echo 'All checks passed'
