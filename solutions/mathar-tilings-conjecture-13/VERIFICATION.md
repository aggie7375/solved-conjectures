[Solution](README.md) · [Proof](PROOF.md) · [Lean source](lean/Main.lean) · [Check output](archive/verification.txt)

# Verification of Mathar’s Conjecture 13

The closed theorem `Mathar.conjecture13` proves [equation (37)](https://arxiv.org/pdf/1311.6135v1#page=22) in the ring of formal power series over the rationals. Its coefficient at every natural index is the cardinality of the specified set of tilings, cast to the rationals. The cast is injective, and the denominator has constant term one. No convergence assumption is needed.

## Comparing the model with the board

* `Board` gives four ordered rows. `Tiled` parses each complete row into single zeros and groups of cells labelled 1, 2, 3, 4. Each group represents a horizontal bar. `Covers` requires length n in each row and identical zero positions. Each zero column is therefore one vertical bar. These labels recover every tile uniquely. Conversely, reading any tiling cell by cell gives these labels. There is no symmetry quotient.
* At a point on a row division, a vertical bar on either side covers both cells on that side. A horizontal bar spanning the point also prevents four distinct bars from meeting. Thus both rows must have a bar ending on the left and a new one starting on the right. `scan` checks that condition on successive columns. Its initial flag is false and it stops at the end, so neither outer edge contributes. `crossings` sums over all three row divisions, as required by [Definition 2](https://arxiv.org/pdf/1311.6135v1#page=1).
* `aligned` proves that equal vertical masks force identical rows. `mem_rows` proves the finite enumeration exact. `rowEquiv` identifies boards with three meetings with rows having one meeting on a single division. `finite_good` and `count_eq` justify the cardinality, including width zero.

## Counting in Lean

The written proof splits at the unique adjacent pair. Lean counts the same words by their first block. Let F and G count zero further adjacent pairs, with the preceding block respectively absent or vertical, and horizontal. Let A and B count one further pair with those same two initial conditions. These are the four cases of `S`. The lemmas `count_step`, `step` and the three lemmas for `H` give

$$
F=1+XF+X^4G,\quad G=1+XF,\qquad
A=XA+X^4B,\quad B=XA+X^4G.
$$

For $D=1-X-X^5$, `aux_zero` gives $DG=1$ and `aux_one` gives $DA=X^8G$. Hence $D^2A=X^8$. The final theorem factors the denominator and applies its formal inverse.

## Reproduction

Run from `solutions/mathar-tilings-conjecture-13/` with Bash, Python 3 and the pinned Lean 4.35.0 toolchain including leanchecker, leanexport and lean4lean. The [manifest](lean/lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). The recorded macOS arm64 run used Python 3.14.7 and locally cached dependencies. On a fresh checkout, optionally populate the Mathlib cache with `(cd lean && lake exe cache get)`.

~~~sh
bash checks/verify.sh
~~~

The build, warning-as-error check and leanchecker replay passed. The export inspection confirmed the theorem name and exactly three axioms, `propext`, `Classical.choice` and `Quot.sound`. The separate lean4lean checker accepted 9,426 declarations. The [log](archive/verification.txt) records the export digest. These checks verify the formal theorem. The comparison with the source definitions is a mathematical interpretation. Priority and independent human review remain unestablished.
