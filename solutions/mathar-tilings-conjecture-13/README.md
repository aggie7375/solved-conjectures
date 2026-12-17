# Mathar’s Conjecture 13 on four-tile meetings

[Proof](PROOF.md) · [Lean theorem](lean/Main.lean) · [Verification](VERIFICATION.md)

Richard J. Mathar posed this question in [*Paving Rectangular Regions with Rectangular Tiles: Tatami and Non-Tatami Tilings* (2013), arXiv:1311.6135v1, §4.1, p. 22, Conjecture 13, equation (37)](https://arxiv.org/pdf/1311.6135v1#page=22).

## Statement and answer

**Proved.** For each integer $n\ge 0$, tile a fixed $4\times n$ rectangle completely with grid-aligned $1\times 4$ bars in either orientation. Let $T_3(n,4)$ count the tilings with exactly three points where four distinct tiles meet. As in [Definitions 2–3](https://arxiv.org/pdf/1311.6135v1#page=1) and the full count in §4.1, keep the board fixed when counting. Then

$$
\sum_{n\ge 0}T_3(n,4)z^n
=\frac{z^8}{(1-z+z^2)^2(1-z^2-z^3)^2}.
$$

A vertical bar fills its column. Otherwise the first uncovered column forces four horizontal bars stacked into a square. Only a boundary between two such squares can produce four-tile meetings, and it produces exactly three. Thus exactly one adjacent pair of squares must occur. Its width is eight, and each side contributes a factor $1/(1-z-z^5)$.

## Prior work and credits

[Aggarwal and Ram, Proposition 2 and Remark 3](https://cs.uwaterloo.ca/journals/JIS/VOL26/Ram/ram3.pdf#page=4) give the unrestricted generating function and composition model. [Czabarka et al., p. 18](https://cs.uwaterloo.ca/journals/JIS/VOL18/Florez/Convolution_final_version_JIS.pdf#page=18) describe the corresponding binary word count for equal letter weights. The weighted count also follows from [Balado and Silvestre, equation (198)](https://arxiv.org/pdf/2602.10005v2#page=57). A word of length $N$ with $r$ horizontal blocks in $m$ runs has width $N+3r$ and $r-m$ adjacent horizontal pairs. The same convolution appears in a different setting in [Codara and D’Antona, Definition 3.3 and Theorem 3.4](https://arxiv.org/pdf/1211.2251#page=4) with $h=4$ and index $n-7$ for $n\ge8$.

[@aggie7375](https://github.com/aggie7375) directed the investigation. GPT-6.3 Astra workers using [Math Harness](https://github.com/aggie7375/math-harness) developed and reviewed the argument. OpenAI Codex checked the attribution, developed the Lean proof with Mathlib and prepared this entry. The result is an application of known counting methods. We make no claim of priority or independent human peer review.
