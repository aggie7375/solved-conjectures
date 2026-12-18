[Statement](README.md) · [Lean proof](lean/Main.lean)

# A reversal at consecutive integers

Fix a real $\tau\ge2547$. Write $D_x=\log(x^2+\tau)-\log(x+\tau)$. At $x=8,9$ we have $x^2+\tau>x+\tau>0$, so both denominators are positive. Neither point uses the special value at $x=1$.

## Compare the numerators

The gamma recurrence and $\Gamma(1)=1$ give $\Gamma(8)=7!=5040$ and $\Gamma(9)=8\Gamma(8)$. Since $8^4=4096<5040$, taking logarithms gives

$$
0<\log\Gamma(9)=\log\Gamma(8)+\log 8
<\frac54\log\Gamma(8).
$$

## Compare the denominators

For $0<a<b$, integrate $1/t$ from $a$ to $b$. The integrand lies strictly between $1/b$ and $1/a$ in the interior, so

$$
\frac{b-a}{b}<\log b-\log a<\frac{b-a}{a}.
$$

Use the upper bound at 8 and the lower bound at 9. This gives

$$
5D_8 < \frac{280}{8+\tau}
\le \frac{288}{81+\tau} < 4D_9.
$$

The middle inequality follows by clearing positive denominators, since

$$
288(8+\tau)-280(81+\tau)=8(\tau-2547)\ge0.
$$

At the endpoint the middle quantities agree, but both outer inequalities remain strict.

## Conclude

Because $\log\Gamma(8)>0$ and $D_8>0$, the two comparisons give

$$
4\log\Gamma(9)D_8 < 5\log\Gamma(8)D_8
<4\log\Gamma(8)D_9.
$$

Dividing by $4D_8D_9>0$ yields $f_\tau(9)<f_\tau(8)$. In particular, $\tau=3000>0$ and $0<8<9$ contradict the conjectured strict increase.
