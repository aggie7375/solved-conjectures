[← All solutions](../../README.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Lean theorem](lean/Verification216.lean)

# Merta’s Conjecture 2.16 on inverse Thue–Morse sequences

**Proved · Number theory · Formalized in Lean 4**

## Original question

Łukasz Merta posed [Conjecture 2.16 in §2.4, p. 12](https://dmtcs.episciences.org/articles/6444/download#page=12) of *Formal inverses of the generalized Thue–Morse sequences and variations of the Rudin–Shapiro sequence*, [DMTCS 22(1), article 15 (2020)](https://doi.org/10.23638/DMTCS-22-1-15), [arXiv:1810.03533v3](https://arxiv.org/abs/1810.03533v3).

For each prime $p$, let $t_m$ be the sum of the base-$p$ digits of $m$ modulo $p$. In $\mathbb F_p[[X]]$ form the series $T$ and its unique compositional inverse $C$ with zero constant term.

$$
T(X)=\sum_{m\ge 0}t_m X^m,\qquad C(X)=\sum_{n\ge 0}c_n X^n,\qquad T(C(X))=C(T(X))=X.
$$

**All three assertions hold.**

1. The proportion of indices $0\le n<N$ with $c_n=0$ tends to one as $N\to\infty$.
2. For every positive integer $L$ there is an $s\ge0$ with $c_{s+j}=0$ for $0\le j<L$.
3. For each $v\in\mathbb F_p\setminus\{0\}$ the lengths of runs of $v$ have a finite maximum. When $p>3$ this maximum is at most $(p+3)/2$.

The same upper bound holds when the nonzero letters in the run may vary.

## Why almost every coefficient vanishes

Look at the base-$p$ expansion of **$n+1$**. If three consecutive digits equal $p-1$, then $c_n=0$. The shift comes from Merta’s auxiliary series $U=X(1-C)$. A coefficient formula for $U$ separates a low-degree polynomial from a factor supported at multiples of a large power of $p$. The three digits place the requested coefficient in the gap between their possible exponents.

Each group of three digits now excludes at least one of $p^3$ choices for a nonzero coefficient. Counting disjoint groups gives density zero for the nonzero terms. The same rule produces $p^j$ consecutive zeros beginning at $(p^3-1)p^j-1$ for every $j\ge0$.

## Prior work and credits

[Merta, pp. 4–12](https://arxiv.org/pdf/1810.03533#page=4) summarizes the binary case from [Gawron and Ulas](https://arxiv.org/abs/1601.04840) and establishes the cases $p=3,5$. Merta also observed that [Conjecture 2.15](../merta-thue-morse-conjecture-2-15/README.md) implies the sharper bound for $p>3$. The [proof here](PROOF.md) obtains the density and zero intervals for every prime and gives a direct derivation of that bound. The Lean proof reuses the [verified 2.15 development](../merta-thue-morse-conjecture-2-15/lean/Merta.lean).

[@aggie7375](https://github.com/aggie7375) directed the investigation and supplied the proposed residue formula and three-digit criterion. GPT-6.3 Astra workers using [Math Harness](https://github.com/aggie7375/math-harness) developed and reviewed the argument. OpenAI Codex derived the direct coefficient argument used in Lean, formalized the result with Mathlib and prepared this entry. No claim of priority or independent human peer review is made.
