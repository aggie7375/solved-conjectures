[All solutions](../../README.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Lean](lean/Main.lean)

# Qi and Guo’s second conjecture on a gamma quotient

**Disproved.** At $\tau=3000$ the function decreases between the two integers $8$ and $9$. In fact, $f_\tau(8)>f_\tau(9)$ for every real $\tau\ge 2547$.

## The question

Feng Qi and Bai-Ni Guo posed this question in *A refinement of a double inequality for the gamma function*, [arXiv:1001.1495v2, Remark 7(2), equation (4.14), p. 7](https://arxiv.org/pdf/1001.1495v2#page=7). The [journal version, §5.2(2), equation (5.4), p. 340](https://publi.math.unideb.hu/paper/1662/download/10_5486_PMD_2012_5010.pdf#page=8) gives the same statement.

For each real $\tau>0$, define

$$
f_\tau(x)=
\begin{cases}
\dfrac{\log\Gamma(x)}{\log(x^2+\tau)-\log(x+\tau)}, & x\ne 1,\\
-(1+\tau)\gamma, & x=1,
\end{cases}
\qquad x>0,
$$

where $\gamma$ is the Euler–Mascheroni constant and $\log$ is the natural logarithm. Is $f_\tau$ strictly increasing on $(0,\infty)$ for every such $\tau$?

## Why 8 and 9 work

From 8 to 9, the numerator grows by a factor strictly less than $5/4$ because $8^4<7!$. For large $\tau$, the ratio of the denominators approaches $72/56=9/7$, which exceeds $5/4$. The [proof](PROOF.md) turns this comparison into an explicit bound that includes $\tau=2547$. The bound is sufficient and no claim of sharpness is made.

## Prior work and credits

The [journal addendum](https://publi.math.unideb.hu/paper/1662/download/10_5486_PMD_2012_5010.pdf#page=9) concerns the first conjecture. Its [monotonicity theorem](https://arxiv.org/pdf/1001.1496#page=1) uses $\log\Gamma(x+1)$ at parameter 1. A [later paper, Conjecture 2.2 and equation (2.7)](https://arxiv.org/pdf/1305.4083#page=5) discusses the unshifted quotient and gives a positive result at $\tau=1$. The counterexample concerns large parameters.

Qi and Guo proposed the conjecture. The counterexample and proof were developed using GPT-6.3 Astra with [Math Harness](https://github.com/aggie7375/math-harness) in an investigation run by [@aggie7375](https://github.com/aggie7375). Codex prepared the Lean formalization and write-up. No claim of priority or independent human peer review is made.
