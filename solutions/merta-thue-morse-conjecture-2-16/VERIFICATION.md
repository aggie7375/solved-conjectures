[Solution](README.md) · [Written proof](PROOF.md) · [Verification output](archive/verification.txt)

# Verification of Merta’s Conjecture 2.16

The closed theorem [`merta_conjecture_2_16 : MertaStatement216`](lean/Verification216.lean) proves all three assertions for every prime. The [specification](lean/Statement216.lean) imports only Mathlib. Its definitions are independent of those used to construct the inverse.

## Matching the original question

Compare the [printed specification](archive/verification.txt) with [Merta’s definitions on pp. 1–3](https://arxiv.org/pdf/1810.03533#page=1) and [§2.4, Conjecture 2.16, p. 12](https://dmtcs.episciences.org/articles/6444/download#page=12).

| Source condition | Formal interpretation |
|---|---|
| Every prime | The outer quantifier ranges over all natural primes, including 2, 3 and 5. |
| Digit sums | Sum `Nat.digits p m`, reduce modulo $p$ and cast to `ZMod p`. The bridge proves equality with the direct cast. |
| Inversion | `PowerSeries.subst Q F` is $F(Q(X))$. The theorem includes existence and uniqueness of a zero-constant two-sided inverse and proves the conclusions for every such inverse. |
| Frequency | The real fraction of zeros among indices $0\le n<N$ tends to one along all natural $N$ tending to infinity. |
| Blocks | Every natural length has a starting index where all entries in that interval are zero. |
| Runs | Each nonzero field element has an attained maximum run length $M$ bounding all intervals constant at that element. Zero length is allowed. Only $2M\le p+3$ requires $p>3$. |

The reused [Merta.lean](lean/Merta.lean) is byte-identical to the [2.15 proof](../merta-thue-morse-conjecture-2-15/lean/Merta.lean). It proves the inverse identities, Frobenius lemmas, quadratic equation, coefficient shift and periodic vanishing result. [Residue.lean](lean/Residue.lean) formalizes the second coefficient argument in §2 of the written proof, cancelling over the integers before reduction. [Block.lean](lean/Block.lean) proves the forbidden triple for every digit position. [Density.lean](lean/Density.lean) counts admissible suffixes and proves the limit. [Runs.lean](lean/Runs.lean) constructs the zero blocks and proves the run bound even for varying nonzero symbols. It invokes the proved 2.15 theorem for the sharper bound.

## Reproduce the checks

Run both commands from `solutions/merta-thue-morse-conjecture-2-16/`. The publication run used macOS arm64, Bash 3.2.57, Python 3.14.7, [Lean 4.35.0](lean/lean-toolchain) and [Mathlib at 56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). The [Lake manifest](lean/lake-manifest.json) pins dependencies. This run reused installed dependencies. On a fresh checkout, the optional command `(cd lean && lake exe cache get)` can populate the cache. Use a Lean toolchain with `leanchecker`, `leanexport` and `lean4lean` available.

~~~sh
bash checks/verify.sh
python3 checks/test_coefficients.py | diff -u archive/coefficients.json -
~~~

### Lean and kernel checks

The [verification script](checks/verify.sh) builds the project, compiles each source with warnings treated as errors, runs [the axiom audit](lean/Audit216.lean) and replays all seven theorem and specification modules with `leanchecker`. It exports the final theorem and dependencies, [checks the target and all exported axioms](checks/inspect_export.py) and runs an independent kernel implementation, Lean4Lean. Each invocation writes logs and the proof export to a new temporary directory.

All eight sources passed. The theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`. There are no unfinished proofs or custom axioms. Lean4Lean checked 19,927 declarations. The [archived run](archive/verification.txt) includes the SHA-256 of the checked export. The temporary directory name was omitted. Serialization can vary between builds.

### Finite tests

The [Python program](checks/test_coefficients.py) computes the auxiliary series by its recurrence and independently compares every coefficient to repeated series division. It tests composition against the original digit sums through degree 64, checks the triple criterion, checks the periodic zeros for $p>3$ and measures runs.

The [recorded results](archive/coefficients.json) cover all 25 primes through 97. The maximum degree for $U$ is 2,304 for primes through 13 and 256 otherwise. All 18,713 coefficient comparisons passed, including 1,567 indices containing the triple. The binary tests also give $[X^3]U=1$ and $c_7=1$, illustrating why two maximal digits are insufficient in general and why the test belongs on $n+1$. These are finite diagnostics. The universal proof uses no experimental assumptions.

## Review scope

Two GPT-6.3 Astra reviewers checked the same draft. The referee compared the statement with the paper and checked reduction, degree bounds and interval endpoints. The checker rederived the coefficient identity by Lagrange inversion and differentiation. Both passed the draft. The kernel checks apply to the formal theorem. Interpreting the source and assessing priority remain separate questions. No independent human peer review is claimed.
