[Statement](README.md) · [Written proof](PROOF.md) · [Lean source](lean/Lines.lean)

# Verification of the eight-point counterexample

## Statement comparison

The [source, §6, first question](https://arxiv.org/pdf/2110.06807v2#page=15) quantifies over all tuples, including collinear configurations. The real plane is the allowed case $q=2$. In Lean, `determined` takes the image of all index pairs $i<j$ with distinct endpoints under the real affine span of the pair. A finite set counts each line once. The function `total` sums the counts after single-entry replacement over every index. The proposition `Admissible` quantifies over every planar tuple and replacement point.

The theorem `Lines.incidence` relates real affine lines to the determinant test. The theorem `Lines.transfer` justifies counting sets of incident indices for integer coordinates. Two determined lines with the same index set contain each other's generating pair and hence coincide. Lean evaluates the original tuple and all eight replacements by kernel reduction.

| Theorem | Conclusion |
|---|---|
| `Lines.original` | The original count is 18. |
| `Lines.replacement` | Every replacement by the origin gives 14. |
| `Lines.sum_replacements` | The replacement sum is 112. |
| `Lines.lower_bound` | Every admissible planar constant at eight points is at least $9/56$. |
| `Lines.violation` | The original count exceeds the proposed constant times the replacement sum. |
| `Lines.disproof` | The proposed constant cannot be the least admissible one for every integer $n\ge 2$ in the plane. |

## Reproduce the checks

Start in this solution directory. The [Python recount](checks/recount.py) uses the standard library. It normalizes the integer coefficients of each line equation after sorting the endpoints, then counts distinct triples.

```sh
python3 checks/recount.py
```

Python 3.14.7 returned `[18, 14, 14, 14, 14, 14, 14, 14, 14]` and both assertions passed. This finite check is separate from the formal proof.

The project pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The checks used prebuilt dependencies at that revision. For a fresh checkout with elan, prepare the environment with the following commands.

```sh
cd lean
lake exe cache get
lake build
```

Run the commands below in the Lean project environment, for example with `lake env bash` from `lean/`. The export and second kernel check require `leanexport` and `lean4lean` on the executable search path.

```sh
mkdir -p .lake/build/lib/lean
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
lean -DwarningAsError=true -o .lake/build/lib/lean/Lines.olean Lines.lean
leanchecker -v Lines
leanexport Lines -- Lines.disproof Lines.lower_bound > .lake/proof.ndjson
leanchecker --from-export .lake/proof.ndjson
lean4lean --import .lake/proof.ndjson
```

Compilation with warnings treated as errors and module replay passed. The default Lean kernel accepted the exported proof. Lean4Lean checked 8,601 declarations. The axiom audit for `lower_bound`, `violation` and `disproof` reported only `propext`, `Classical.choice` and `Quot.sound`.

The formal proof covers the planar counterexample. It suffices to disprove the general assertion. It does not compute the exact best constant. These checks establish neither historical priority nor independent human review.
