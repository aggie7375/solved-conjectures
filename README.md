# Solved Conjectures

A collection of mathematical proofs and counterexamples maintained by [@aggie7375](https://github.com/aggie7375). Each entry identifies the original question, states the result and links to the argument and its verification record.

## Results

<!-- catalog:start -->

| Added | Conjecture | Field | Outcome | Evidence |
|---|---|---|---|---|
| 2026-12-03 | [Fokam Souop–Bitjoka grid conjecture](solutions/fokam-souop-bitjoka-grid/README.md) · [§9, Problem 6](https://arxiv.org/abs/2611.38607v1) | Graph theory | **Proved** · The minimum abelian Cayley host order for an $r \times r$ grid is $r(r+2)$ for $r \ge 3$. | [Proof](RESEARCH_REPORT.md) · [Checks](VERIFICATION_LOG.txt) · [Lean](GridConjecture.lean) |

<!-- catalog:end -->

## Reading a result

Start with the title for the statement, hypotheses and reproduction instructions. **Proved** means the argument establishes the stated conjecture. **Disproved** means the entry gives a counterexample or a proof of the negation. The verification record describes which checks were performed and their scope. A formal proof checks the encoded statement. Publication here does not imply peer review or a priority claim.

## Adding a solution

Each new result lives in its own directory under [solutions](solutions/). The [publishing guide](AGENTS.md) explains how to prepare the proof, document checks and update this index. The original grid project remains at the repository root for stable citations and reproducible builds.
