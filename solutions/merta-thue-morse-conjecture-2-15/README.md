[← All solutions](../../README.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Lean theorem](lean/Verification.lean)

# Merta’s Conjecture 2.15 on inverse Thue–Morse sequences

**Proved · Number theory · Formalized in Lean 4**

## Original question

Łukasz Merta posed [Conjecture 2.15 in §2.4, p. 12](https://dmtcs.episciences.org/articles/6444/download#page=12) of *Formal inverses of the generalized Thue–Morse sequences and variations of the Rudin–Shapiro sequence*, [DMTCS 22(1), article 15 (2020)](https://doi.org/10.23638/DMTCS-22-1-15), [arXiv:1810.03533v3](https://arxiv.org/abs/1810.03533v3).

Fix a prime $p>3$. Let $t_m$ be the sum of the base-$p$ digits of $m$, reduced modulo $p$. Over $\mathbb F_p$, form the generating series $T$ and its unique compositional inverse $C$ with zero constant term.

$$
T(X)=\sum_{m\ge 0}t_m X^m,\qquad C(X)=\sum_{m\ge 0}c_m X^m,\qquad T(C(X))=C(T(X))=X.
$$

**The answer is yes.** For every integer $n\ge 0$ and every integer $i$ with $(p+1)/2\le i\le p-2$,

$$
c_{pn+i}=0.
$$

For example, when $p=7$ the coefficients at both $7n+4$ and $7n+5$ vanish for all $n\ge 0$.

## Why a whole interval vanishes

Merta’s auxiliary series $U=X(1-C)$ satisfies a quadratic equation whose linear coefficient involves only powers of $X^p$. Completing the square gives a unit $V$ with $V^2=(1-U^p)^2+4X$. Since $p$ is odd, we can write $V=(V^2)^{(p+1)/2}/V^p$. Only the $4X$ terms can change an exponent’s residue modulo $p$, and there are at most $(p+1)/2$ of them. Shifting back from $U$ to $C$ gives exactly the asserted zeros.

The [proof](PROOF.md) derives the equation from the digit definition. The [formal statement](lean/Statement.lean) retains the printed upper endpoint and requires both inverse identities.

## Attribution and prior work

Merta introduced the problem and derived the auxiliary equation in [§2.1, equation (4)](https://arxiv.org/pdf/1810.03533#page=3). He established the entire $p=5$ case in the [proof of Theorem 2.13 and Remark 2.14](https://dmtcs.episciences.org/articles/6444/download#page=11).

[@aggie7375](https://github.com/aggie7375) directed the investigation using [Math Harness](https://github.com/aggie7375/math-harness). A GPT-6.3 Astra checker derived the square-completion proof while reviewing an argument by Lagrange inversion. OpenAI Codex formalized the square-completion proof in Lean with Mathlib and prepared this entry. The [verification record](VERIFICATION.md) describes the machine checks. No claim of priority or independent human peer review is made.
