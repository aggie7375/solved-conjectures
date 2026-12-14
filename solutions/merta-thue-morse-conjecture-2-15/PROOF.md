[Statement and credits](README.md) · [Verification](VERIFICATION.md) · [Lean proof](lean/Merta.lean)

# A square-completion proof of Merta’s Conjecture 2.15

Fix a prime $p>3$. Let $t_m\in\mathbb F_p$ be the sum of the base-$p$ digits of $m$ modulo $p$, and let $T(X)=\sum_{m\ge0}t_m X^m$. Since $t_0=0$ and $t_1=1$, there is a unique series $C(X)=\sum_{m\ge0}c_m X^m$ with zero constant term and $T(C(X))=X$. Indeed, in each positive degree $m$ the unknown $c_m$ occurs with coefficient one, and all other terms depend only on earlier coefficients. The same construction gives a right compositional inverse of $C$, which by associativity must be $T$.

We prove $c_{pn+i}=0$ for every integer $n\ge0$ and $(p+1)/2\le i\le p-2$. All calculations take place in formal power series over $\mathbb F_p$. For any such series $H$, Frobenius gives $H(X)^p=H(X^p)$, since it fixes every coefficient and the identity holds in every finite truncation.

## 1. From digits to a quadratic equation

Put $Y=(1-X)T$. For $m\ge1$, the coefficient $y_m$ of $Y$ is $t_m-t_{m-1}$, and $y_0=0$. Removing the least significant digit gives $t_m=m+t_{\lfloor m/p\rfloor}$ in $\mathbb F_p$. Thus

$$
y_m=1+t_{\lfloor m/p\rfloor}-t_{\lfloor(m-1)/p\rfloor}.
$$

The two floors are equal unless $p$ divides $m$. When $m=pk$ with $k\ge1$, their contribution is $t_k-t_{k-1}=y_k$. In both cases $y_m=1+[X^m]Y^p$. Comparing coefficients, including the zero constant term, yields

$$
Y-Y^p=\sum_{m\ge1}X^m=\frac{X}{1-X}.
$$

Substitute $C$ for $X$. This is valid because $C(0)=0$. With $U=Y(C)=X(1-C)$ we get

$$
1+U-U^p=\frac{1}{1-C}.
$$

Multiplying by $U$ recovers [Merta’s equation (4), p. 3](https://arxiv.org/pdf/1810.03533#page=3), written here as

$$
U^2+(1-U^p)U=X.
$$

## 2. Complete the square

Set $B=1-U^p$ and $V=2U+B$. The quadratic equation gives

$$
V^2=B^2+4X.
$$

Since $U(0)=0$, we have $V(0)=1$, so $V$ is a unit. Put $d=(p+1)/2$. The identity $2d=p+1$ now gives

$$
V=(V^2)^d(V^{-1})^p=(B^2+4X)^d(V^{-1})^p.
$$

Both $B$ and $(V^{-1})^p$ belong to the subring $\mathbb F_p[[X^p]]$ of series supported on multiples of $p$. In the binomial expansion

$$
V=\sum_{j=0}^{d}\binom{d}{j} 4^j X^j B^{2(d-j)}(V^{-1})^p,
$$

the summand indexed by $j$ has exponents only of the form $j+pk$ with $k\ge0$. Since $d<p$, no exponent of $V$ can have residue in $d+1,\ldots,p-1$. Subtracting $B$ affects only residue zero, and $2$ is invertible in $\mathbb F_p$. Consequently $U=(V-B)/2$ also vanishes in every residue class strictly between $d$ and $p$.

## 3. Shift back to the inverse

Let $m=pn+i$ with $n\ge0$ and $d\le i\le p-2$. We have $m>0$ and $d<i+1\le p-1$. Therefore

$$
0=[X^{pn+i+1}]U=[X^{m+1}]\,(X-XC)=-c_m.
$$

This proves the [full conjecture](https://dmtcs.episciences.org/articles/6444/download#page=12), including $n=0$ and both endpoints. $\square$
