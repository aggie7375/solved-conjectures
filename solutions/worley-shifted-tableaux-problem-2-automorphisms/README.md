[All results](../../README.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Lean](lean/Cells.lean)

# Rigidity of the shifted standard Young tableau tree

**An alternative proof in Lean 4.** Matt Walker and Abduallah Ahmed gave an [earlier proof of this theorem](https://doi.org/10.5281/zenodo.25366369), including the stronger reconstruction result used below. This entry gives a different argument for the same conclusion.

## Question and answer

Dale R. Worley proposed the question in [*On the combinatorics of tableaux — A notebook of open problems*, v3, §1, Problem 2, page 1](https://arxiv.org/pdf/2509.25446v3#page=1).

Take every finite, unmarked shifted standard Young tableau, including the empty tableau, as a vertex. Join two vertices when deleting the largest entry of one gives the other. Forget the edge directions and all labels. Must every graph automorphism fix every vertex?

**Yes.** The proof covers the automorphism assertion only. Problem 2 also asks about counting vertices at each level below a given vertex. The proof uses the branching structure and leaves that separate census question aside.

## Why the tree remembers the rows

The distance to the nearest vertex with one child determines the first row length once the size is known. This identifies the unique move that extends the first row. Repeating that move puts the first row far enough ahead that all short growth paths of the remaining rows are visible. Induction recovers the entire shape, so an automorphism cannot exchange siblings.

[Worley.lean](lean/Worley.lean) proves rigidity for growth histories. [Cells.lean](lean/Cells.lean) defines traditional cell fillings, proves the two representations are isomorphic as trees and establishes `Worley.filling_rigidity` for the undirected graph.

## Prior work and credits

- Henry Turcotte, [*The tree of standard Young tableaux: automorphisms and the rank census*, §5](https://github.com/hturcotte1/syt-tree-automorphisms/blob/ce6e14963ad0d5690fd5c9b615353b7bf24d6843/for_worley/manuscript.md), records the degree characterization and the reduction to distinguishing siblings, and reports fixation through depth 60.
- Matt Walker and Abduallah Ahmed, [*The tree of shifted standard Young tableaux has no nontrivial automorphisms*, §§3–6](https://zenodo.org/records/25366369), prove that equal-size strict partitions with isomorphic rooted growth trees coincide. Both arguments recognize staircases by their single child. Walker and Ahmed use complementation inside a staircase and reconstruct partitions from corner-removal trees. The [proof here](PROOF.md) instead reconstructs the tail one row at a time.
- [@aggie7375](https://github.com/aggie7375) ran the investigation using GPT-6.3 Astra and [Math Harness](https://github.com/aggie7375/math-harness). Astra proposed the first-row argument. Codex prepared the finite-depth proof, Lean formalization and write-up, with a separate AI referee checking the argument and definitions. The [verification record](VERIFICATION.md) documents priority and scope. No claim of first proof, first formalization or human peer review is made.
