# Verification and prior work

[Statement](README.md) · [Proof](PROOF.md) · [Run transcript](archive/verification.txt)

## Priority check, 18 December 2026

**An earlier public proof covers the full automorphism assertion.** Matt Walker and Abduallah Ahmed, [*The tree of shifted standard Young tableaux has no nontrivial automorphisms*](https://doi.org/10.5281/zenodo.25366369), appeared on Zenodo on 18 December 2026. [DataCite](https://api.datacite.org/dois/10.5281/zenodo.25366369) registered the version at 03:13:51 UTC, before the argument underlying this entry was produced later that day. The two DOI records ending in 25366368 and 25366369 represent the same work.

I checked the source file distributed with the [Zenodo record](https://zenodo.org/records/25366369) against its recorded checksum. Sections 3–6 identify staircases, use a large enclosing staircase to pass to a complementary removal tree, and recover the starting shape. The resulting theorem for equal-size shapes and its consequence for siblings cover the present claim. The empty tableau has a unique degree, so specifying the root makes no difference here. This entry uses the distance to a nearest staircase and then extends and freezes the first row to compare the tails. The shared use of staircases and the difference in reconstruction are both material to the comparison.

Other checks included the following.

- [Worley v3, §1, Problem 2](https://arxiv.org/pdf/2509.25446v3#page=1) and the [author’s notebook](https://theworld.com/~worley/Math/problem-notebook.pdf#page=1) distinguish the shifted automorphism question from the census question and ordinary tableaux. The latter notebook cites [Turcotte §5](https://github.com/hturcotte1/syt-tree-automorphisms/blob/ce6e14963ad0d5690fd5c9b615353b7bf24d6843/for_worley/manuscript.md) for finite evidence. Turcotte reports fixation through depth 60.
- [Ordinary tableaux with bounded rows](https://doi.org/10.5281/zenodo.21538867), [Young–Fibonacci tableaux](https://doi.org/10.5281/zenodo.21538865) and the [ordinary extension-count question](https://mathoverflow.net/questions/444983) have different hypotheses or conclusions.
- Searches covered arXiv, the web, public GitHub issues and commits, [OpenFrontiers](https://openfrontiers.vercel.app/problems/tableaux-2), OpenAlex, Semantic Scholar and DataCite. Queries included the source identifier, shifted tableau trees, strict partitions, Schur graph paths, rigidity, sibling subtrees and rank census. The DataCite title and related-identifier searches found the Walker–Ahmed record. The OpenFrontiers listing was unassessed. Citation indexes and status pages can lag behind public deposits.

The search does not establish priority for the row argument or the Lean formalization. No independent human peer review is claimed.

## What Lean checks

[Worley.lean](lean/Worley.lean) represents a tableau by its complete sequence of strict shapes. The proof distinguishes one child from multiple children by matching pairs in both directions at finite depth. It reconstructs width, restricts paths to the tail after first-row extensions, then uses induction on the rows. It derives root fixation and orientation from undirected adjacency.

[Cells.lean](lean/Cells.lean) defines a grid independently. In zero-based coordinates row i begins at column i. Positive entries occupy precisely the diagram and use each label from 1 through its size once. Adjacent entries increase strictly to the right and down. Zero denotes an absent cell. One-step containment preserves each old positive entry and increases the size by one.

- `Worley.history_filling_equivalence` proves the two inverse identities and the correspondence of directed edges. The forward map labels new cells. The inverse deletes successive maxima.
- `Worley.neighbors_iff` and `Worley.read_neighbors` transport undirected adjacency in both directions.
- `Worley.filling_rigidity` states that any bijection on these fillings preserving and reflecting undirected adjacency equals the identity. There is no bound on size or hypothesis about the preservation of shape, rank, labels or root.

A separate AI referee checked the original argument and both Lean representations and compiled the files independently. The distance convention includes the current vertex. The referee also checked that finite truncations include sufficient extra depth to recognize one-child vertices.

## Reproduction

From this solution directory, with Lean 4.35.0, its matching Lake and leanchecker on PATH, Python 3.10 or later with assertions enabled, and shasum installed, run

```sh
sh checks/verify.sh
```

The [script](checks/verify.sh) uses only Lean’s bundled libraries and the Python standard library. The [recorded run](archive/verification.txt) started without a build cache in this entry, with Lean 4.35.0 and Python 3.14.7. Both modules built. All four Lean files passed with warnings treated as errors. [Audit.lean](lean/Audit.lean) printed the statements, definitions and axiom dependencies. The audited theorems used only `propext`, `Classical.choice` and `Quot.sound`. Both module replays and both fresh replays passed. Fresh replay checks imported declarations too, using the same Lean kernel.

[Examples.lean](lean/Examples.lean) checks the empty history and two different fillings of shape (3,1). The [coordinate check](checks/Worley-referee-check.py) tested 1,023 nonempty diagrams through width 10. The [tree signature check](checks/check_worley.py) distinguished all same-size shapes among 101,983 strict partitions of sizes 0 through 60. The maximum depth needed in that range was 19. These finite tests are separate from the proof of the infinite theorem.
