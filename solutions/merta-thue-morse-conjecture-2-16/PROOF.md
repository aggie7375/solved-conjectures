[Statement](README.md) · [Verification](VERIFICATION.md) · [Lean](lean/Verification216.lean)

# Proof of Merta’s Conjecture 2.16

## Theorem

For a prime $p$ and $m\ge0$, let $t_m$ be the sum of the base-$p$ digits of $m$ modulo $p$. Write

$$
T(X)=\sum_{m\ge0}t_mX^m,\qquad
C(X)=\sum_{n\ge0}c_nX^n,\qquad T(C(X))=C(T(X))=X
$$

in $\mathbb F_p[[X]]$, with $C(0)=0$. Here $c_n$ denotes the paper's $c_n^{(p)}$, a coefficient of the **compositional** inverse. For every prime the claims are

1. $\displaystyle\lim_{N\to\infty}N^{-1}\#\{0\le n<N:c_n=0\}=1$.
2. For every positive integer $L$ there exists $s\ge0$ with $c_{s+j}=0$ for $0\le j<L$.
3. For every $v\in\mathbb F_p\setminus\{0\}$, intervals constant at $v$ have a finite maximum length $M_v$. If $p>3$, then $2M_v\le p+3$.

## 1. Deriving the auxiliary equation

We derive [Merta’s equation (4)](https://dmtcs.episciences.org/articles/6444/download#page=3) directly. The identities $t_0=0$ and $t_1=1$ give a unique zero-constant compositional inverse. Indeed the coefficient of the next unknown term in the composition is always multiplied by the linear coefficient one, giving a unique solution recursively. The same applies to the other composition and associativity identifies the two inverses.

Write $m=pa+r$ with $0\le r<p$. Removing the last digit yields $t_m=t_a+r=t_a+m$ in the field. Summing the two terms yields

$$
T(X)=(1+X+\cdots+X^{p-1})T(X^p)+\frac{X}{(1-X)^2}
=(1-X)^{p-1}T(X)^p+\frac{X}{(1-X)^2}.
$$

The second equality uses Frobenius on the prime field. Thus $Y=(1-X)T$ satisfies $Y-Y^p=X/(1-X)$. Substitute $C$ and set $U=X(1-C)$. Then $Y(C)=U$ and

$$
U-U^p=\frac{C}{1-C},\qquad U(1+U-U^p)=X.
$$

In particular, for

$$
A(u)=1+u-u^p,\qquad F(u)=uA(u),\qquad D(u)=1+2u-u^p,
$$

we have $F(U)=X$ and $U(F)=u$ by uniqueness. Also

$$
c_0=0,\qquad c_n=-[X^{n+1}]U\quad(n\ge1).
\tag{1}
$$

The exception at zero matters because $[X]U=1$.

## 2. Coefficient substitution without dividing modulo $p$

For all $m\ge0$ we claim

$$
\boxed{[X^m]U=[u^m]\,uD(u)A(u)^{-m-1}.}
\tag{2}
$$

**Formal residues.** Lift $F$ with the same coefficients to $\mathbb Z[u]$ and let $V$ be its inverse. The recursion above is integral and gives $V\bmod p=U$. Temporarily work over $\mathbb Q$. For a Laurent series $H$ bounded below, substitution preserves residue in the form

$$
\operatorname{Res}_X H(X)\,dX=\operatorname{Res}_u H(F(u))F'(u)\,du.
$$

For a monomial of exponent $k\ne-1$, the transformed expression is the derivative of $F^{k+1}/(k+1)$ and has zero residue. For $k=-1$, $F'/F=1/u+A'/A$ has residue one. Only finitely many monomials can contribute, since $F$ has order one. Apply this to $H(X)=V(X)X^{-m-1}$. Using $V(F)=u$ gives

$$
[X^m]V=[u^m]\,uF'(u)A^{-m-1}.
$$

Both sides are integral because $A(0)=1$. Reducing $F'=1+2u-(p+1)u^p$ modulo $p$ gives $D$ and proves (2). In particular this reduction never requires $1/m$ in $\mathbb F_p$.

**Direct proof of (2) used in [Lean](lean/Residue.lean).** For a unit $a\in\mathbb Z[[u]]$ put $b=a^{-1}$. For $m>0$ differentiate $b^m$ to get $(b^m)'=-m a'b^{m+1}$. Taking the coefficient of degree $m-1$ and cancelling the nonzero integer $m$ in $\mathbb Z$ gives

$$
[u^m]\,(a+ua')b^{m+1}=[u^m]b^m+[u^{m-1}]a'b^{m+1}=0.
$$

Take $a=1+u-u^p$ and reduce. With $Q=A^{-1}$ this says $[u^m]DQ^{m+1}=0$ for $m>0$. For any field series $H$ we now have

$$
[u^m] H(F)DQ^{m+1}=[X^m]H.
$$

At zero all unit factors have constant coefficient one. For positive $m$, write $H=H(0)+XG$. The constant contribution vanishes by the preceding identity. Since $FQ=u$, the remaining coefficient is $[u^{m-1}]G(F)DQ^m$, proving the assertion by induction. Set $H=U$ to get (2). This second argument proves the required substitution entirely within ordinary power series.

## 3. Three consecutive maximal digits force a zero

Let three consecutive base-$p$ digits of $m$ equal $p-1$ starting at position $j$, where the units position is zero. Set $q=p^j$ and $P=p^{j+3}=p^3 q$. Equivalently

$$
m=aP+P-q+r,\qquad a\ge0,\quad 0\le r<q.
$$

Indeed the three digits contribute $(p-1)(1+p+p^2)q=P-q$, the bottom $j$ digits contribute $r$ and the prefix contributes $aP$.

Set $d=q-1-r\ge0$. Then $m+1+d=(a+1)P$. The bottom $j$ digits of $d$ are the digitwise complements of those of $r$. This packages the entire low part of the exponent into one polynomial. Frobenius gives

$$
uD A^{-m-1}=\underbrace{uD A^{d}}_{\text{polynomial}}
\underbrace{(Q^{a+1})^P}_{\text{supported on multiples of }P}.
$$

The first factor has degree at most

$$
p+1+pd=pq+1-pr\le pq+1<P-q.
$$

Indeed $(p^3-p-1)q>1$ even at $p=2,q=1$. Every exponent of the product therefore has residue less than $P-q$ modulo $P$. But $m\bmod P=P-q+r$. Equation (2) proves $[X^m]U=0$. This works for arbitrary prefix and suffix, overlaps and triples starting at the units digit.

## 4. Density along every initial segment

Let $B=p^3$. For any $N\ge1$ take $k=\lfloor\log_B N\rfloor$, so $B^k\le N<B^{k+1}$. If $0\le n<N$ and $c_n\ne0$, (1) implies that $m=n+1$ avoids the triple. Write $m$ in $k+1$ base-$B$ digits with leading zeros if necessary. Each digit represents three aligned base-$p$ digits. The digit $B-1$ is forbidden in each place. Avoiding these aligned triples is a necessary condition, even though triples can also cross boundaries.

The map $n\mapsto n+1$ is injective and $n+1\le N<B^{k+1}$. Thus

$$
0\le\frac{\#\{n<N:c_n\ne0\}}{N}
\le\frac{(B-1)^{k+1}}{B^k}
=(B-1)(1-1/B)^k\longrightarrow0 .
$$

Here $p$ is fixed and $k\to\infty$. Subtracting from one proves the required natural frequency for arbitrary $N$.

## 5. Explicit intervals of zeros

Take $a=0$ in the triple rule and vary $r$ from $0$ to $q-1$. After shifting by (1), every position in

$$
[P-q-1,\ P-2]
$$

is zero. This interval has $q=p^j$ terms. For any prescribed length $L$, choose $j$ with $p^j\ge L$ and take its first $L$ terms.

## 6. Finite maxima and the sharper bound

Taking $j=0$ in the triple rule forces $c_{Ba+B-2}=0$ for every $a\ge0$. From any starting position a forced zero occurs within offset $B-1$. This bounds any run with no zero by $p^3-1$, including for $p=2,3$. These bounds of 7 and 26 are sufficient and weaker than the known small-prime maxima.

For $p>3$, [Conjecture 2.15](../merta-thue-morse-conjecture-2-15/PROOF.md) gives

$$
c_{pa+i}=0\qquad\left(a\ge0,\quad\ell=\frac{p+1}2\le i\le p-2\right).
\tag{3}
$$

For completeness, (3) also follows directly from (2). Take $m=pa+r$, $(p+3)/2\le r\le p-1$, and $h=p-1-r$. Then $uD A^{-m-1}=uD A^h (Q^{a+1})^p$. Regard $u^p$ as an independent variable $v$ in the first factor. The polynomial $u(1+2u-v)(1+u-v)^h$ has degree at most $h+2=p+1-r<r$ in $u$. Restoring $v=u^p$ and multiplying by the sparse second factor can only add multiples of $p$ to these exponents. Degree $m$ is impossible. The shift $i=r-1$ gives exactly (3).

Between the last forced zero of one period and the first of the next there are $p-1-(p-2)+\ell=(p+3)/2$ available positions. The initial gap has just $\ell$. Thus every consecutive nonzero interval, even with varying letters, obeys the desired bound. For each fixed $v\ne0$, the set of lengths of intervals constant at $v$ is bounded in the naturals and contains zero by the empty-interval convention. Its greatest element belongs to the set and is attained. This proves the last assertion and completes the proof. $\square$
