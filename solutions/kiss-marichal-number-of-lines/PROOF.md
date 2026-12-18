[Statement and credits](README.md) · [Verification](VERIFICATION.md) · [Lean theorem](lean/Lines.lean)

# Eight points on two axes

For the line count $d$ in [Kiss and Marichal, §6](https://arxiv.org/pdf/2110.06807v2#page=15), the best constant for eight points in the plane satisfies

$$
K_8^*\ge \frac{9}{56}>\frac{4}{25}.
$$

**Construction.** Take $q=2$, $n=8$ and $z=(0,0)$. Let $X$ consist of the eight distinct points

$$
A_j=(j,0),\qquad B_j=(0,j),\qquad j=1,2,3,4.
$$

The statement permits collinear points and allows any replacement point.

**Before replacement.** Pairs within either group determine the two coordinate axes. Every remaining pair $A_a,B_b$ determines the line

$$
\frac{x}{a}+\frac{y}{b}=1.
$$

It meets the axes at precisely $A_a$ and $B_b$, so its intercepts recover the pair uniquely. None of these lines is an axis. Thus $d(X)=2+4\cdot4=18$.

**After replacement.** Replace any one entry by $z$ to obtain $X_i^z$. One axis retains three nonzero points and the other retains four. Both axes are still determined, and every pair containing $z$ determines one of them. The remaining cross-pairs give exactly $3\cdot4$ distinct lines by the same intercept argument. Hence $d(X_i^z)=14$ for all eight indices.

**Comparison.** Any admissible constant $K$ must satisfy $18\le K(8\cdot14)$, so

$$
K\ge\frac{18}{112}=\frac{9}{56}
=\frac{4}{25}+\frac{1}{1400}.
$$

The proposed value $(8-2+2/8)^{-1}=4/25$ therefore fails the defining inequality. This single planar case disproves the universal conjecture. The same configuration also works in any higher dimension by appending zero coordinates. $\square$
