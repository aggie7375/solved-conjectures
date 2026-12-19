[← All solutions](../../README.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Lean theorem](lean/BetheFour.lean)

# França and Brondani’s conjecture for four-level Bethe trees

**Proved · Spectral graph theory · Formalized in Lean 4**

Every generalized Bethe tree with four levels has exactly four distinct main adjacency eigenvalues. This settles the case left open by Yan and Wang.

## The four-level question

Let $d_1,d_2,d_3$ be integers at least two. In the rooted tree $\mathcal B(d_1,d_2,d_3)$ the root forms level one, each vertex at level $i\le 3$ has degree $d_i$, and level four consists of leaves. An adjacency eigenvalue is **main** if some eigenvector for it has nonzero coordinate sum. Must there always be four such eigenvalues?

**Yes.** Put $a=d_1$, $b=d_2-1$, $c=d_3-1$ and $s=a+b+c$. The main eigenvalues are

$$
\pm\sqrt{\frac{s+\sqrt{s^2-4ac}}{2}}
\quad\text{and}\quad
\pm\sqrt{\frac{s-\sqrt{s^2-4ac}}{2}}.
$$

Summing the adjacency equations on each level gives just four possible values. The difficulty is showing that none disappears when we take the coordinate sum. The [proof](PROOF.md) shows that a disappearing value would have to be an integer and then rules it out by divisibility.

## Source and scope

Francisca Andréa Macedo França stated the even-level conjecture in [her 2015 thesis, Conjectura 7.9](https://pep.ufrj.br/images/documentos/Teses/2015/Francisca_Franca.pdf). França and André Ebling Brondani proposed it in [*On the main spectrum of generalized Bethe trees*](https://doi.org/10.1016/j.laa.2021.07.001), *Linear Algebra and its Applications* **628** (2021), 56–71. Their results include ordinary Bethe trees and quasi-regular complete trees.

Zhidan Yan and Wei Wang restated the conjecture and disproved it for every even $k\ge6$ in [*Disproof of a conjecture on the main spectrum of generalized Bethe trees*](https://doi.org/10.1016/j.laa.2022.01.001), *Linear Algebra and its Applications* **639** (2022), 18–23. See [arXiv:2201.01101v1, §1, Conjecture 1 and the remark following Theorem 2, p. 2](https://arxiv.org/pdf/2201.01101v1#page=2). The case $k=2$ is immediate. The result here concerns precisely $k=4$. The general even-level assertion remains false.

## Credits

In a [Math Harness](https://github.com/aggie7375/math-harness) investigation run by [@aggie7375](https://github.com/aggie7375), GPT-6.2 Sol identified the four-level question and proposed the common-factor reduction during assessment. Two GPT-6.3 Astra workers completed proofs, one without the proposed approach. Astra synthesized the argument and performed the referee and checker reviews. Codex subsequently checked the argument, developed the shorter elimination proof presented here, wrote the Lean formalization and prepared this entry. The [verification record](VERIFICATION.md) explains the literature follow-up. No claim of publication priority or independent human peer review is made.
