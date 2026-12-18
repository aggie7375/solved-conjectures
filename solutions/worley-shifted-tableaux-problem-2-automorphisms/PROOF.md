# Recovering a shifted shape one row at a time

[Statement and credits](README.md) · [Verification](VERIFICATION.md)

**Theorem.** Every automorphism of the undirected containment tree of shifted standard Young tableaux is the identity.

This is an alternative proof of the [Walker–Ahmed theorem](https://doi.org/10.5281/zenodo.25366369). We prove their equal-size reconstruction conclusion using finite truncations and induction on the number of rows.

## Tableaux as paths

A strict partition $\lambda=(\lambda_1>\cdots>\lambda_\ell>0)$ of size $n$ has $\lambda_i$ cells in row $i$, starting in column $i$. A shifted standard tableau fills these cells with $1,\ldots,n$ exactly once each, strictly increasingly along rows and down columns. Include the empty shape and filling.

Keeping the entries through any given label leaves a shifted diagram. Each retained row is an initial segment, and each retained cell below row one forces the cell immediately above it. The shift of one column means that each nonempty row below the first forces a strictly longer preceding row. Conversely, along a chain of strict shapes starting at the empty shape and adding one box per step, putting the step number in the new box gives a standard filling. Every required left or upper neighbor must already be present. These operations are inverse, and deleting the largest label deletes the last step.

Let $T(\lambda)$ be the rooted tree of all finite one-box growth paths starting at $\lambda$, rooted at the path of length zero. Paths that reach the same shape by different routes remain distinct. Below a fixed tableau of shape $\lambda$ the descendant tree is exactly $T(\lambda)$. Write $T_d(\lambda)$ for the first $d$ steps, including the root.

## 1. The width is visible at finite depth

Put $H(w)=w(w+1)/2$. In a nonempty shape of width $w=\lambda_1$, increasing the first row is always legal. A lower row can grow precisely when the preceding row is at least two boxes longer. One may append a new row of length one precisely when the last part exceeds one. Thus the nonempty shapes with exactly one child are the staircases $\delta_r=(r,r-1,\ldots,1)$.

The nearest vertex with one child in $T(\lambda)$ lies at distance

$$h(\lambda)=H(w)-n.$$

Here the root counts, so a staircase has distance zero. Every reachable staircase has width at least $w$. Conversely, $\lambda_i\le w-i+1$, so we can complete the rows in order from top to bottom to obtain $\delta_w$, adding any missing rows. Once the preceding row is complete it is strictly longer than the target row. Thus all additions are legal, proving the formula.

Since $w\le n$, observing through depth $H(n)+1$ suffices to find this distance. The last extra level ensures we see the actual children of every vertex inspected through depth $H(n)$. Strict increase of $H$ now recovers $w$ from $h$ and $n$. This comparison only uses a common starting size. Corresponding vertices at depth $j$ have common size $n+j$.

## 2. Removing the first row

**Lemma.** Suppose $\lambda$ and $\mu$ have the same size and $T_D(\lambda)\cong T_D(\mu)$ as rooted trees for every finite $D$. Then $\lambda=\mu$.

Induct on the number of rows of $\lambda$. When it is empty the size condition forces $\mu$ to be empty. Otherwise both shapes have positive size $n$, and Section 1 gives a common width $w$. Write the shapes as $(w,\alpha)$ and $(w,\beta)$. Their tails have common size $n-w$.

Fix any desired tail depth $d\ge0$. Set $k=d+1$, $L=k+d$, and choose an isomorphism of the two truncations to depth

$$D=L+H(n+L)+1.$$

At every vertex of depth $j\le L$, the remaining truncation has depth at least $H(n+j)+1$. Consequently the isomorphism preserves all widths through depth $L$. Among the children of a vertex at depth less than $L$, the unique one whose width increases must therefore correspond to its counterpart.

Follow this distinguished child $k$ times on both sides. The resulting shapes are $(w+k,\alpha)$ and $(w+k,\beta)$. For the next $d$ steps retain all paths that keep the width constant. The chosen isomorphism restricts to an isomorphism of these two rooted trees of paths, since both it and its inverse preserve the width comparisons.

Deleting the fixed first row identifies each retained path with a tail path whose width stays strictly below $w+k$. Conversely, prepend the fixed part $w+k$ at every step of such a path. This reverses deletion and preserves parenthood. The restriction costs no tail paths through depth $d$. Indeed the initial tail width is at most $w-1$ (zero for an empty tail), and each step increases it by at most one. Thus it stays at most $w-1+d<w+k$.

We have proved $T_d(\alpha)\cong T_d(\beta)$ for arbitrary $d$. The induction hypothesis applies directly, with no need to make the chosen isomorphisms compatible across depths. Hence $\alpha=\beta$ and $\lambda=\mu$. ∎

## 3. From shapes to individual vertices

The empty tableau is the only vertex of undirected degree one. Every nonempty tableau has a parent and can extend its first row. Therefore every graph automorphism fixes the root and preserves depth, hence also parenthood.

At a fixed vertex the automorphism permutes its children. Distinct children have distinct shapes of equal size because each adds the same next label in a different cell. If two such children correspond under the automorphism, their rooted descendant trees and all their finite truncations are isomorphic. The lemma forces their shapes to agree, so they must be the same child. Induction on depth fixes every vertex. ∎
