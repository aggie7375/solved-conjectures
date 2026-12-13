[← All solutions](../../README.md) · [Written proof](PROOF.md) · [Verification](VERIFICATION.md) · [Lean theorem](lean/GridConjecture.lean)

# Fokam Souop–Bitjoka grid conjecture

**Proved · Graph theory · Formalized in Lean 4**

## Original question

Rigobert Fokam Souop and Laurent Bitjoka asked for the smallest finite abelian Cayley graph that contains the square grid as an **induced** subgraph. Their [paper](https://arxiv.org/abs/2611.38607v1), *Minimum abelian Cayley hosts: complete multipartite graphs, double stars, and a lower bound for the tree problem of Babai and Sós*, states the conjecture in Section 9, Problem 6.

Write $P_r$ for the path on $r$ vertices. For a graph $G$, let $\eta(G)$ be the minimum order of a finite abelian group $\Gamma$ for which some inverse-closed set $S \subseteq \Gamma \setminus \{0\}$ makes $G$ an induced subgraph of $\mathrm{Cay}(\Gamma,S)$.

For every integer $r \ge 3$,

$$\eta(P_r \square P_r) = r(r+2).$$

## Proof idea

The construction in Proposition 4.4 of the original paper gives the upper bound. Map the grid vertex $(i,j)$ to $i+(r+1)j$ modulo $r(r+2)$, with connection set $\{\pm 1,\pm(r+1)\}$.

The lower bound is the central step. A smaller host must have degree four, apart from three exceptional parameter triples. The local geometry of the grid forces the surviving degree-four embeddings to be affine. A lattice packing argument then rules out every smaller order. Separate finite arguments eliminate the three exceptions.

The [complete proof](PROOF.md) treats arbitrary finite abelian groups. The [Lean theorem](lean/GridConjecture.lean) establishes both the construction and the lower bound. The [verification guide](VERIFICATION.md) distinguishes the formal theorem from the finite computational searches.

## Research record

[Search history](archive/SEARCH_LOG.md) · [Verification output](archive/VERIFICATION_LOG.txt) · [Benchmark results](archive/benchmark_results.json)
