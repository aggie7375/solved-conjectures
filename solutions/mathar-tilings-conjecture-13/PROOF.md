[Solution](README.md) · [Verification](VERIFICATION.md) · [Lean](lean/Main.lean)

# A proof of Mathar’s Conjecture 13

## Statement

On a fixed $4\times n$ rectangle, let $T_3(n,4)$ count complete tilings by grid-aligned $1\times4$ bars in either orientation with exactly three points where four distinct tiles meet. Count tilings without identifying rotations or reflections. Then, as a formal power series,

$$
\sum_{n\ge0}T_3(n,4)z^n=\frac{z^8}{(1-z+z^2)^2(1-z^2-z^3)^2}.
$$

This is [Mathar, §4.1, Conjecture 13, equation (37)](https://arxiv.org/pdf/1311.6135v1#page=22), with the conventions of [Definitions 2 and 3](https://arxiv.org/pdf/1311.6135v1#page=1).

## Proof

[Aggarwal and Ram, §2, p. 4, Proposition 2 and Remark 3](https://cs.uwaterloo.ca/journals/JIS/VOL26/Ram/ram3.pdf#page=4) give the unrestricted generating function and the bijection with compositions into parts $1$ and $k$, respectively. We give the decomposition for $k=4$ and track the additional crossing condition.

Let $V$ denote one vertical tile of width $1$, and let $H$ denote a $4\times4$ block of four horizontal tiles.

In the leftmost column of any nonempty remaining rectangle, a vertical tile, if present, fills the entire column. Otherwise all four cells belong to horizontal tiles starting in that column, forcing an $H$ block. Removing the forced block leaves another rectangle of height four. Induction from the empty rectangle therefore gives a bijection between tilings and words over $\{V,H\}$ of total width $n$, assigning widths $1$ and $4$ respectively.

Inside an $H$ block, horizontally adjacent cells in the same row belong to the same tile. A $V$ block has no interior vertical grid line. At a block boundary involving $V$, the two incident cells on its side belong to one tile. None of these positions permits four distinct tiles to meet.

At an $HH$ boundary, each of the three interior row divisions has four distinct incident tiles. Different boundaries have different horizontal coordinates. Consequently the crossing count is exactly three times the number of occurrences of $HH$, including overlapping occurrences.

Exactly three crossings thus require exactly one occurrence of $HH$. Every qualifying word factors uniquely as

$$
L\,HH\,R,
$$

where both flanks avoid $HH$, the left flank is empty or ends in $V$, and the right flank is empty or begins in $V$. Conversely these conditions exclude every additional occurrence.

In $L$, each $H$ must be followed immediately by $V$. Pairing each such $H$ with that $V$ gives a unique decomposition into blocks $V$ and $HV$. Conversely every sequence of these blocks is an admissible left flank. Its generating function is

$$
F(z)=\sum_{j\ge0}(z+z^5)^j=\frac1{1-z-z^5}.
$$

Reversal gives a width-preserving bijection between the two flank classes. The distinguished pair $HH$ contributes width eight. Hence

$$
\sum_{n\ge0}T_3(n,4)z^n=z^8F(z)^2=\frac{z^8}{(1-z-z^5)^2}.
$$

Finally, direct multiplication gives

$$
(1-z+z^2)(1-z^2-z^3)=1-z-z^5.
$$

Substitution yields exactly Mathar’s equation (37),

$$
\boxed{\displaystyle\sum_{n\ge0}T_3(n,4)z^n=\frac{z^8}{(1-z+z^2)^2(1-z^2-z^3)^2}}.
$$

All inversions are valid in $\mathbb Z[[z]]$ because the denominators have constant term one. This establishes the identity for every stated coefficient. $\square$
