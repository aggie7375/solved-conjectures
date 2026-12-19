[Statement](README.md) · [Verification](VERIFICATION.md) · [Lean source](lean/BetheFour.lean)

# The main spectrum of a four-level generalized Bethe tree

**Theorem.** For every triple of integers $d_1,d_2,d_3\ge2$, the tree $\mathcal B(d_1,d_2,d_3)$ has exactly four distinct main adjacency eigenvalues.

## 1. Four possible eigenvalues

Write $a=d_1$, $b=d_2-1$, $c=d_3-1$. These are the numbers of children at the three internal levels. Thus $a\ge2$ and $b,c\ge1$. The level sizes are $1,a,ab,abc$.

The adjacency matrix is real symmetric. Its eigenspace for $t$ is nonorthogonal to the all-ones vector exactly when some real eigenvector for $t$ has nonzero coordinate sum. Denote the sums of such an eigenvector on successive levels by $m_0,m_1,m_2,m_3$, starting at the root.

Summing the eigenvector equation over each level counts each parent once per child and every child once. Hence

$$
m_1=tm_0,\qquad am_0+m_2=tm_1,\qquad
bm_1+m_3=tm_2,\qquad cm_2=tm_3.
$$

If $m_0=0$, the first three equations force all sums to vanish, a contradiction. Substitution gives $m_2=(t^2-a)m_0$ and $m_3=(t^3-(a+b)t)m_0$. The last equation now gives

$$
Q(t)=t^4-(a+b+c)t^2+ac=0.
$$

This is the level reduction underlying [Yan and Wang, Lemma 3](https://arxiv.org/pdf/2201.01101v1). The summation above applies to arbitrary eigenvectors, including those whose entries vary within a level.

Conversely, for any real root $t$ of $Q$, assign the following common values to the vertices on successive levels.

$$
abc,\qquad bct,\qquad c(t^2-a),\qquad t^3-(a+b)t.
$$

At the root the neighbor sum is $abct$. At levels two and three the sums are $abc+bc(t^2-a)=bct^2$ and $bct+c(t^3-(a+b)t)=ct(t^2-a)$. At a leaf the required equality $c(t^2-a)=t(t^3-(a+b)t)$ is exactly $Q(t)=0$. The vector is nonzero and its coordinate sum is $abcP(t)$, where

$$
P(t)=t^3+t^2+(1-a-b)t+1-a.
$$

We will show that $Q$ and $P$ have no common real root.

## 2. A common root would be an integer

Suppose both polynomials vanish at $t$. Put $D=ac+1-a$. Eliminating the leading terms twice gives

$$
R(t)=(t-1)P(t)-Q(t)=ct^2+bt-D,
$$

$$
c^2P(t)-(ct+c-b)R(t)=Lt+K,
$$

where

$$
L=c^2(1-b)-(a-1)c-b(c-b),\qquad
K=c^2-(a-1)c-bD.
$$

Thus $Lt+K=0$. If $L=0$, then $K=0$ as well. But $D-c=(a-1)(c-1)\ge0$, so $K=0$ would give

$$
bc\le bD=c^2-(a-1)c<c^2.
$$

This forces $b<c$, in which case the first term of $L$ is nonpositive and its other two terms are strictly negative. Consequently $L\ne0$ and $t=-K/L$ is rational. Since $P$ is monic with integer coefficients, $t$ is an integer. Indeed, writing $t=p/q$ in lowest terms with $q>0$ and clearing denominators gives $q\mid p^3$, so $q=1$.

## 3. The integer obstruction

Set $h=b-(t^2+1-a)$, an integer. From $P(t)=0$ we get $(t+1)(t^2+1-a)=bt$, hence

$$
b=(t+1)h,\qquad a=t^2+1-th.
$$

Substitution into $(t^2-a)(t^2-c)=bt^2$, which is $Q(t)=0$, yields

$$
(th-1)c=-(h+1)t^2.
$$

For $t=0$ this would give $c=0$. For $t>0$ we have $h\ge1$ because $b>0$, so the left side is nonnegative and the right side negative.

For $t<0$ we have $t\ne-1$ because $b>0$. Write $t=-n$ and $h=-k$, where $n\ge2$ and $k\ge1$. Then

$$
(nk-1)c=(k-1)n^2.
$$

Positivity of the left side forces $k\ge2$. Since $\gcd(nk-1,n)=1$, it follows that $nk-1$ divides $k-1$. This contradicts $0<k-1<nk-1$. Thus every real root of $Q$ is main.

## 4. Counting the roots

With $s=a+b+c$, we have

$$
0<s^2-4ac=(a-c)^2+2b(a+c)+b^2<s^2.
$$

The equation in $t^2$ therefore has two distinct positive roots $(s\pm\sqrt{s^2-4ac})/2$. Taking both signs of the square root of each yields four distinct real values. Section 1 excludes all other main eigenvalues. $\square$
