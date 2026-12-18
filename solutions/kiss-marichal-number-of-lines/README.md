[← All solutions](../../README.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Lean theorem](lean/Lines.lean)

# Kiss and Marichal’s conjecture on the number of lines

**Disproved · Discrete geometry · Formalized in Lean 4**

Four points on each of two intersecting lines give a counterexample. At eight points the conjectured constant is $4/25$, but the configuration requires at least $9/56$.

## Original question

Gergely Kiss and Jean-Luc Marichal posed the first question in [§6, p. 15 of *Nonstandard n-distances based on certain geometric constructions*](https://arxiv.org/pdf/2110.06807v2#page=15) (arXiv:2110.06807v2). The best constant is defined in [§1](https://arxiv.org/pdf/2110.06807v2#page=2).

Fix integers $q,n\ge 2$. For a tuple $X=(x_1,\ldots,x_n)$ of points in $\mathbb R^q$, let $d(X)$ count the distinct straight lines determined by pairs of distinct points among its entries. Write $X_i^z$ for the tuple with entry $i$ replaced by $z$. Let $K_n^*$ be the least constant such that

$$
d(X)\le K_n^*\sum_{i=1}^n d(X_i^z)
$$

for all such tuples and every $z\in\mathbb R^q$. Is $K_n^*=(n-2+2/n)^{-1}$ for every $n\ge 2$?

## Why the intersection matters

Choose the origin as the replacement point and place four nonzero points on each coordinate axis. Each replacement removes four lines joining opposite axes. It adds no lines because both axes survive. The [proof](PROOF.md) counts 18 lines initially and 14 after any replacement.

The authors give a concyclic example attaining the proposed ratio. Their [earlier constants paper, Table 1](https://arxiv.org/pdf/1907.06586#page=3) records bounds that at $n=8$ give $4/25\le K_8^*<1/6$ in the plane. The counterexample improves this lower bound without determining the exact value.

## Credits

Kiss and Marichal proposed the conjecture. In a [Math Harness](https://github.com/aggie7375/math-harness) investigation run by [@aggie7375](https://github.com/aggie7375), GPT-6.2 Sol found the configuration during difficulty assessment. GPT-6.3 Astra checked the counting argument during literature review. Codex prepared the formalization, separate computational check and exposition. No priority or independent human peer review is claimed.
