[Solution](README.md) · [Written proof](PROOF.md) · [Verification output](archive/verification.txt)

# Verification of Merta’s Conjecture 2.15

The closed Lean theorem is [`merta_conjecture_2_15 : MertaStatement`](lean/Verification.lean). The [formal proof](lean/Merta.lean) uses the square-completion argument in [PROOF.md](PROOF.md). It proves the result for all admissible indices without a finite search.

## Statement comparison

[Statement.lean](lean/Statement.lean) imports only Mathlib and specifies the problem independently of the proof definitions. The [bridge theorem](lean/Verification.lean) connects those definitions to the specification. Compare the printed type in the [audit output](archive/verification.txt) with [Merta’s definitions, pp. 1–3](https://arxiv.org/pdf/1810.03533#page=1) and [Conjecture 2.15, p. 12](https://dmtcs.episciences.org/articles/6444/download#page=12).

| Source condition | Formal interpretation |
|---|---|
| Prime $p>3$ | The outer quantifier ranges over all natural numbers with hypotheses `Nat.Prime p` and `3 < p`. |
| Digit sums modulo $p$ | Sum `Nat.digits p n`, reduce modulo $p$ and cast into `ZMod p`. The bridge proves equality with the direct cast used in the proof. |
| Compositional inverse | `PowerSeries.subst Q F` means $F(Q(X))$. The statement requires zero constant term and both compositions equal to $X$. It asserts existence and uniqueness and proves the coefficient claim for every such inverse. |
| Residue interval | Both endpoints are inclusive. The specification retains $(p+(p-4))/2$ and the bridge proves it equals $p-2$. Since $p$ is odd, $(p+1)/2$ is exact. |
| Every $n\ge0$ | The conclusion is `coeff (p * n + i) Q = 0` for natural $n,i$ subject only to the residue bounds. These include every admissible integer $i$ and allow $n=0$. |

The lemma `support_bound` proves the residue restriction by induction on the number of factors in the binomial expansion. The step either absorbs a $p$th power or shifts the coefficient by one. The lemma `U_shift` then translates the auxiliary coefficient at $pn+i+1$ to the desired inverse coefficient at $pn+i$.

## Reproduction

Run from `solutions/merta-thue-morse-conjecture-2-15/`. The project pins [Lean 4.35.0](lean/lean-toolchain) and [Mathlib at 56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) with a [dependency manifest](lean/lake-manifest.json). The verification run used macOS arm64, Bash 3.2.57, Python 3.14.7 and the Lean toolchain’s `leanchecker`, `leanexport` and `lean4lean`.

On a fresh checkout, obtain the Mathlib cache with `(cd lean && lake exe cache get)` if desired. The recorded run reused locally installed pinned dependencies. For the full check run

~~~sh
bash checks/verify.sh
~~~

The [script](checks/verify.sh) enters `lean/`, builds the project with Lake and checks each file with `-DwarningAsError=true`. It runs the [axiom audit](lean/Audit.lean), replays the three mathematical modules with `leanchecker`, and exports the closed theorem. A [Python script](checks/inspect_export.py) checks the final exported theorem name and the axiom list. Lean4Lean checks the exported declarations. Each run writes its logs and export to a fresh temporary directory.

## Observed results

The collection checkout passed the checks on 13 December 2026. The [recorded output](archive/verification.txt) includes the theorem types, axiom reports and export checksum.

- Lake built the project. All four Lean files passed with warnings treated as errors.
- The final theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The export contained the same three axioms.
- `leanchecker` replayed `Statement`, `Merta` and `Verification`. Lean4Lean checked 16,493 declarations.

The earlier automated review examined a Lagrange inversion argument. The checker also derived the square-completion proof, which is the argument formalized and published here. Machine verification establishes the formal theorem. Correspondence with the paper still involves reading its definitions and statement. These checks do not establish publication priority or independent human peer review.
