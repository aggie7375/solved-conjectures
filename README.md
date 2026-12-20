# Solved Conjectures

[![Catalog and grid proof](https://github.com/aggie7375/solved-conjectures/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/aggie7375/solved-conjectures/actions/workflows/verify.yml)

A collection of proofs and counterexamples maintained by [@aggie7375](https://github.com/aggie7375) in [aggie7375/solved-conjectures](https://github.com/aggie7375/solved-conjectures). Select a title for the precise statement and proof idea, or follow the source link to the original question.

## Results

<!-- catalog:start -->

| Added | Conjecture | Field | Outcome | Evidence |
|---|---|---|---|---|
| 2026-12-20<br>Gemini 4 Helium | [Alanazi and Saikia’s Conjecture 7.1 on restricted overpartitions](solutions/alanazi-saikia-overpartition-conjecture-7-1/README.md) · [Section 7, Conjecture 7.1](https://arxiv.org/abs/2612.27900v1) | Number theory | **Proved** · For every integer $k\ge 1$ and $n\ge 0$, the restricted overpartition count $\overline{P}_{13,2}(4\cdot 13^k(n+1)-1)$ is divisible by $13^k$. | [Proof](solutions/alanazi-saikia-overpartition-conjecture-7-1/PROOF.md) · [Checks](solutions/alanazi-saikia-overpartition-conjecture-7-1/VERIFICATION.md) · [Lean](solutions/alanazi-saikia-overpartition-conjecture-7-1/lean/P132/Main.lean) |
| 2026-12-18<br>GPT-6.3 Astra | [França and Brondani’s conjecture for four-level Bethe trees](solutions/franca-brondani-four-level-bethe-trees/README.md) · [§1, Conjecture 1, four-level case, p. 2](https://arxiv.org/pdf/2201.01101v1#page=2) | Spectral graph theory | **Proved** · Every four-level generalized Bethe tree has exactly four distinct main adjacency eigenvalues. | [Proof](solutions/franca-brondani-four-level-bethe-trees/PROOF.md) · [Checks](solutions/franca-brondani-four-level-bethe-trees/VERIFICATION.md) · [Lean](solutions/franca-brondani-four-level-bethe-trees/lean/BetheFour.lean) |
| 2026-12-18<br>GPT-6.3 Astra | [Kiss and Marichal’s conjecture on the number of lines](solutions/kiss-marichal-number-of-lines/README.md) · [§6, first open problem, p. 15](https://arxiv.org/pdf/2110.06807v2#page=15) | Discrete geometry | **Disproved** · Four points on each coordinate axis force $K_8^*\ge 9/56\gt 4/25$, exceeding the proposed constant. | [Proof](solutions/kiss-marichal-number-of-lines/PROOF.md) · [Checks](solutions/kiss-marichal-number-of-lines/VERIFICATION.md) · [Lean](solutions/kiss-marichal-number-of-lines/lean/Lines.lean) |
| 2026-12-18<br>GPT-6.3 Astra | [Worley’s shifted tableau tree — an alternative proof](solutions/worley-shifted-tableaux-problem-2-automorphisms/README.md) · [§1, Problem 2, automorphism assertion](https://arxiv.org/pdf/2509.25446v3#page=1) | Enumerative combinatorics | **Proved** · A row-by-row reconstruction proves Walker and Ahmed’s rigidity result for the unlabeled tree of shifted standard Young tableaux. | [Proof](solutions/worley-shifted-tableaux-problem-2-automorphisms/PROOF.md) · [Checks](solutions/worley-shifted-tableaux-problem-2-automorphisms/VERIFICATION.md) · [Lean](solutions/worley-shifted-tableaux-problem-2-automorphisms/lean/Cells.lean) |
| 2026-12-17<br>GPT-6.3 Astra | [Qi and Guo’s second conjecture on a gamma quotient](solutions/qi-guo-gamma-remark-7-2/README.md) · [Remark 7(2), equation (4.14)](https://arxiv.org/pdf/1001.1495v2#page=7) | Real analysis | **Disproved** · The proposed strict increase fails because $f_\tau(8)\gt f_\tau(9)$ for every real $\tau\ge 2547$. | [Proof](solutions/qi-guo-gamma-remark-7-2/PROOF.md) · [Checks](solutions/qi-guo-gamma-remark-7-2/VERIFICATION.md) · [Lean](solutions/qi-guo-gamma-remark-7-2/lean/Main.lean) |
| 2026-12-16<br>GPT-6.3 Astra | [Mathar’s Conjecture 13 on four-tile meetings](solutions/mathar-tilings-conjecture-13/README.md) · [§4.1, Conjecture 13, equation (37)](https://arxiv.org/pdf/1311.6135v1#page=22) | Enumerative combinatorics | **Proved** · Tilings of a fixed $4\times n$ board by $1\times4$ bars with exactly three four-tile meetings have generating function $z^8/(1-z-z^5)^2$. | [Proof](solutions/mathar-tilings-conjecture-13/PROOF.md) · [Checks](solutions/mathar-tilings-conjecture-13/VERIFICATION.md) · [Lean](solutions/mathar-tilings-conjecture-13/lean/Main.lean) |
| 2026-12-14<br>GPT-6.3 Astra | [Merta’s Conjecture 2.16 on inverse Thue–Morse sequences](solutions/merta-thue-morse-conjecture-2-16/README.md) · [§2.4, Conjecture 2.16](https://arxiv.org/abs/1810.03533v3) | Number theory | **Proved** · For every prime $p$, zeros have density one and occur in arbitrarily long blocks, while nonzero runs have finite length bounded by $(p+3)/2$ when $p \ge 5$. | [Proof](solutions/merta-thue-morse-conjecture-2-16/PROOF.md) · [Checks](solutions/merta-thue-morse-conjecture-2-16/VERIFICATION.md) · [Lean](solutions/merta-thue-morse-conjecture-2-16/lean/Verification216.lean) |
| 2026-12-13<br>GPT-6.3 Astra | [Merta’s Conjecture 2.15 on inverse Thue–Morse sequences](solutions/merta-thue-morse-conjecture-2-15/README.md) · [§2.4, Conjecture 2.15](https://arxiv.org/abs/1810.03533v3) | Number theory | **Proved** · For every prime $p \ge 5$, the inverse digit-sum series has zero coefficients in every residue class from $(p+1)/2$ through $p-2$ modulo $p$. | [Proof](solutions/merta-thue-morse-conjecture-2-15/PROOF.md) · [Checks](solutions/merta-thue-morse-conjecture-2-15/VERIFICATION.md) · [Lean](solutions/merta-thue-morse-conjecture-2-15/lean/Verification.lean) |
| 2026-12-03<br>Gemini 4 Neon | [Fokam Souop–Bitjoka grid conjecture](solutions/fokam-souop-bitjoka-grid/README.md) · [§9, Problem 6](https://arxiv.org/abs/2611.38607v1) | Graph theory | **Proved** · The minimum abelian Cayley host order for an $r \times r$ grid is $r(r+2)$ for $r \ge 3$. | [Proof](solutions/fokam-souop-bitjoka-grid/PROOF.md) · [Checks](solutions/fokam-souop-bitjoka-grid/VERIFICATION.md) · [Lean](solutions/fokam-souop-bitjoka-grid/lean/GridConjecture.lean) |

<!-- catalog:end -->

## Reading the evidence

**Proved** marks a proof of the stated conjecture. **Disproved** marks a counterexample or a proof of its negation. Each result includes a written argument and a verification record. When a Lean proof is available, the record explains how its formal statement relates to the original question. Publication here does not imply independent peer review or priority.

## Repository layout

Each result has its own [solution directory](solutions/). The first four files form the public record. The remaining directories are included where relevant.

```text
solutions/<slug>/
├── README.md          Statement, source and proof idea
├── PROOF.md           Complete mathematical argument
├── VERIFICATION.md    Scope of checks and reproduction commands
├── result.json        Metadata for the catalog
├── lean/              Formal proof and pinned dependencies
├── checks/            Verifiers, searches and benchmarks
└── archive/           Historical logs and supporting evidence
```

## Adding a result

Follow the [publishing guide](AGENTS.md) to create an entry, check the evidence and regenerate the table. Before pushing a new result, record the exact name and version of the AI model that produced the solution in the entry’s `solver_model` field in `result.json`. The catalog puts that credit below the date. Credit the solving model, not a model that only reviewed or published the result; if the model is unconfirmed, ask before publishing. Run `python3 scripts/catalog.py --check` from the repository root to validate the index without changing files. The [verification workflow](.github/workflows/verify.yml) also runs the grid solution's Python verifier and Lean axiom audit.
