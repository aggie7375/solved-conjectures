[Statement](README.md) · [Written proof](PROOF.md) · [Lean source](lean/BetheFour.lean)

# Verification of the four-level case

## Statement comparison

[Yan and Wang, pp. 1–2](https://arxiv.org/pdf/2201.01101v1) count the root as level one. The three integer degrees are at least two, and the last level consists of leaves. The Lean theorem `Bethe.four_main_eigenvalues` takes the original three degrees and proves that a finite set of cardinality four contains exactly the main eigenvalues.

The formalization models the canonical tree by paths of child indices. Every tree of the prescribed type can be labelled this way by numbering the children at each vertex. Relabelling permutes coordinates and preserves both the adjacency equations and their sum. This labelling argument is the correspondence with the published graph definition. The Lean file works directly with the canonical tree and does not include a separate graph-isomorphism theorem.

| Lean declaration in `Bethe` | Meaning |
|---|---|
| `Vec`, `AdjEq` | An arbitrary real vector on the vertices and the neighbor-sum equation at every vertex. Branch counts are $d_1,d_2-1,d_3-1$. |
| `mass`, `Main` | The sum of all coordinates and the existence of an eigenvector with nonzero sum. This excludes the zero vector and expresses nonorthogonality to the all-ones vector. |
| `necessary` | Summing the equations on each level shows that every main eigenvalue satisfies the quartic. |
| `sum_ne` | The coordinate-sum cubic cannot vanish at a real root of the quartic. |
| `witness`, `main_iff` | Explicit eigenvectors prove the converse for the full parameter range. |
| `four`, `four_main_eigenvalues` | The spectrum has the form $\{-v,-u,u,v\}$ with $0\lt u\lt v$, hence has cardinality four. |

## Checks and receipts

* [Original verification](archive/original-verification.txt) records the formalization follow-up.
* [Publication verification](archive/publication-verification.txt) records the rerun with this entry's pinned Lake environment. Source and exported proof SHA-256 digests agree with the original run.

Lean 4.35.0 compiled the source with warnings treated as errors. The final theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. Leanchecker replayed the module and the default Lean kernel accepted the exported proof. Lean4Lean independently checked 10,916 declarations. The [Lake manifest](lean/lake-manifest.json) pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The publication check used prebuilt dependencies at the pinned revisions.

## Reproduction

Start in this solution directory. With elan installed, prepare a fresh checkout as follows.

```sh
cd lean
lake exe cache get
lake build
```

From `lean/`, start `lake env bash` and run the commands below. The export and independent kernel check require `leanexport` and `lean4lean` on the executable search path. Start with an empty export path if you wish to retain earlier outputs.

```sh
set -eu
mkdir -p .lake/build/lib/lean
lean --version
shasum -a 256 BetheFour.lean
lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/BetheFour.olean BetheFour.lean
leanchecker -v BetheFour
leanexport BetheFour -- Bethe.four_main_eigenvalues > .lake/proof.ndjson
shasum -a 256 .lake/proof.ndjson
leanchecker --from-export .lake/proof.ndjson
lean4lean --import .lake/proof.ndjson
```

## Review and literature

Two separate automated reviews passed the earlier common-factor argument. The [written proof](PROOF.md) and Lean file use a subsequent elimination argument in place of its quadratic and cubic factor cases. Both keep the integer obstruction.

The original automated literature review ended uncertain about two DOI records. A separate follow-up matched the Zenodo, DataCite and OpenAlex metadata. One concerns [cone multipliers](https://doi.org/10.5281/zenodo.25188787), the other [core-shell quantum models](https://doi.org/10.5281/zenodo.24951918). Neither presents a result on Bethe trees.

The follow-up found no earlier resolution of this four-level case. For example, the [diameter-four classification](https://doi.org/10.1016/j.disc.2026.115498) and the [diameter-five classification](https://arxiv.org/abs/2607.13577) concern different families. Here two leaves below different children of the root are distance six apart, and no pair is farther apart. The literature search was nonexhaustive. Formal verification does not establish publication priority or independent human acceptance.
