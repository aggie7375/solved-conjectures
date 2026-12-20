# Proof of Conjecture 7.1 of arXiv:2612.27900v1

**Statement (Alanazi–Saikia, arXiv:2612.27900v1, Conjecture 7.1).**
Let $f_m := \prod_{j \ge 1}(1 - q^{mj})$ and define $\overline{P}_{13,2}(n)$ by
$$\sum_{n \ge 0} \overline{P}_{13,2}(n) q^n = \frac{f_2^2 f_{13}^2 f_{52}}{f_1^2 f_4 f_{26}^2}.$$
Then for all integers $k \ge 1$ and all integers $n \ge 0$,
$$\overline{P}_{13,2}\bigl(4 \cdot 13^k (n + 1) - 1\bigr) \equiv 0 \pmod{13^k}.$$

---

## Proof

Throughout, let $\tau \in \mathbb{H}$, $q := e^{2\pi i \tau}$, and $\eta(\tau) := q^{1/24} \prod_{j \ge 1}(1 - q^j)$.
Let $\chi_{13}(d) := \bigl(\frac{d}{13}\bigr) = \bigl(\frac{13}{d}\bigr)$ be the quadratic Dirichlet character modulo $13$ (note $\chi_{13}(-1) = +1$).
For a positive integer $m$ and a $q$-series $g(\tau) = \sum_{n} c_n q^n$, let $(U_m g)(\tau) := \frac{1}{m}\sum_{j=0}^{m-1} g\!\left(\frac{\tau+j}{m}\right) = \sum_n c_{mn} q^n$.

### Step 1. Modularity of $L_k$ on $\Gamma_0(26)$ with character $\chi_{13}$

Define
$$F(\tau) := q \sum_{n \ge 0} \overline{P}_{13,2}(n) q^n = \frac{\eta(2\tau)^2 \eta(13\tau)^2 \eta(52\tau)}{\eta(\tau)^2 \eta(4\tau) \eta(26\tau)^2}.$$
We check Newman's criterion on $\Gamma_0(104)$:
- $\sum_\delta r_\delta = -2 + 2 - 1 + 2 - 2 + 1 = 0$ (weight $0$),
- $\sum_\delta \delta r_\delta = -2 + 4 - 4 + 26 - 52 + 52 = 24 \equiv 0 \pmod{24}$,
- $\sum_\delta (104/\delta) r_\delta = -208 + 104 - 26 + 16 - 8 + 2 = -120 \equiv 0 \pmod{24}$,
- $\prod_\delta \delta^{r_\delta} = 2^{2-2-2+2} \cdot 13^{2-2+1} = 13$.

Thus $F \in M_0^!(\Gamma_0(104), \chi_{13})$ (holomorphic on $\mathbb{H}$). By Ligozat's formula, the order of an $\eta$-quotient $\prod_{\delta \mid N} \eta(\delta \tau)^{r_\delta}$ at a cusp $1/d$ ($d \mid N$, width $w_d = N / \gcd(d^2, N)$) is $\frac{w_d}{24} \sum_\delta \frac{\gcd(d,\delta)^2}{\delta} r_\delta$. For $F$ on $\Gamma_0(104)$, the orders at the cusps $d \in \{1, 2, 4, 8, 13, 26, 52, 104\}$ are
$$\{1:-5,\; 2:1,\; 4:-1,\; 8:-1,\; 13:5,\; 26:-1,\; 52:1,\; 104:1\}.$$

Recall the standard Atkin–Lehner level-lowering lemma for $U_p$: if $f \in M_0^!(\Gamma_0(p^2 M), \chi)$ with $\operatorname{cond}(\chi) \mid pM$, then $U_p f \in M_0^!(\Gamma_0(pM), \chi)$. Indeed, for $\gamma = \begin{pmatrix} \alpha & \beta \\ pMc & \delta \end{pmatrix} \in \Gamma_0(pM)$ and each $j \in \{0,\dots,p-1\}$, since $\gcd(\alpha, p) = \gcd(\delta, p) = 1$, choosing the unique $j' \in \{0,\dots,p-1\}$ with $p \mid (\beta + \delta j - j'(\alpha + pMcj))$ defines a bijection $j \mapsto j'$ on $\{0,\dots,p-1\}$ and gives
$$\gamma_j := \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix} \gamma \begin{pmatrix} 1 & j' \\ 0 & p \end{pmatrix}^{-1} = \begin{pmatrix} \alpha + pMcj & (\beta + \delta j - j'(\alpha + pMcj))/p \\ p^2 Mc & \delta - pMcj' \end{pmatrix} \in \Gamma_0(p^2 M),$$
whose lower-right entry is congruent to $\delta \pmod{pM}$, so $\chi(\delta(\gamma_j)) = \chi(\delta)$.

Applying this twice with $p=2$ ($104 \to 52 \to 26$, noting $\operatorname{cond}(\chi_{13}) = 13 \mid 26$), the function
$$L_0(\tau) := (U_4 F)(\tau) = (U_2 U_2 F)(\tau) = \sum_{m \ge 1} \overline{P}_{13,2}(4m - 1) q^m$$
lies in $M_0^!(\Gamma_0(26), \chi_{13})$ and is holomorphic on $\mathbb{H}$. Likewise, applying the same identity with $p=13$, $M=2$ to $\gamma = \begin{pmatrix} \alpha & \beta \\ 26c & \delta \end{pmatrix} \in \Gamma_0(26)$ and each $j \in \{0,\dots,12\}$, the unique $j' \in \{0,\dots,12\}$ with $13 \mid (\beta + \delta j - j'(\alpha + 26cj))$ defines a bijection $j \mapsto j'$ on $\{0,\dots,12\}$ and yields
$$\gamma_j := \begin{pmatrix} 1 & j \\ 0 & 13 \end{pmatrix} \gamma \begin{pmatrix} 1 & j' \\ 0 & 13 \end{pmatrix}^{-1} = \begin{pmatrix} \alpha + 26cj & (\beta + \delta j - j'(\alpha + 26cj))/13 \\ 338c & \delta - 26cj' \end{pmatrix} \in \Gamma_0(26),$$
whose lower-right entry is congruent to $\delta \pmod{26}$, so $\chi_{13}(\delta(\gamma_j)) = \chi_{13}(\delta)$. Hence $U_{13}$ preserves $M_0^!(\Gamma_0(26), \chi_{13})$ and holomorphicity on $\mathbb{H}$. Setting
$$L_k(\tau) := (U_{13}^k L_0)(\tau) = \sum_{m \ge 1} \overline{P}_{13,2}\bigl(4 \cdot 13^k m - 1\bigr) q^m \qquad (k \ge 0),$$
we have $L_k \in M_0^!(\Gamma_0(26), \chi_{13})$ (holomorphic on $\mathbb{H}$) for all $k \ge 0$. Conjecture 7.1 is equivalent to
$$L_k(\tau) \in 13^k \mathbb{Z}[\![q]\!] \qquad \text{for all } k \ge 1.$$

---

### Step 2. Cusp-order bounds for $U_2$, $L_0$, and $U_{13}$ on $\Gamma_0(13)$ and $\Gamma_0(26)$

First note that for every $N \in \{104, 52, 26\}$ and every $d \mid N$, we have $13 \mid d w_d$ (where $w_d = N/\gcd(d^2, N)$), so every cusp of $\Gamma_0(N)$ is regular for $\chi_{13}$ and all cusp orders are integers. Moreover, for each $N \in \{104, 52, 26\}$ and every $d \mid N$, $\phi(\gcd(d, N/d)) = 1$, so there is a unique $\Gamma_0(N)$-cusp class per divisor $d$ (represented by $1/d$, with width $w_d$).

**Cusp orders of $L_0 = U_2(U_2 F)$:** Let $M \in \{52, 26\}$ and $f \in M_0^!(\Gamma_0(2M), \chi_{13})$, and represent the cusp $1/d$ ($d \mid M$) by $M_d(\infty)$ with $M_d = \begin{pmatrix} 1 & 0 \\ d & 1 \end{pmatrix}$ and local parameter $q_d = e^{2\pi i t}$ via $t \mapsto M_d(w_d t)$. Tracking $T_{d,j} := \begin{pmatrix} 1 & j \\ 0 & 2 \end{pmatrix} M_d \begin{pmatrix} w_d & 0 \\ 0 & 1 \end{pmatrix}$ ($j \in \{0,1\}$) for $U_2 f$:
- If $2 \nmid d$ ($d \in \{1, 13\}$): $j = 0$ sends $\infty \mapsto \frac{1}{2d}$ (cusp class $2d$, width $w_d/2$ on $\Gamma_0(2M)$) with $A^{-1} T_{d,0}$ upper-triangular of diagonal ratio $w_d/2$ (multiplier $\frac{w_d/2}{w_d/2} = 1$), while $j = 1$ sends $\infty \mapsto \frac{1+d}{2d}$ (since $d$ is odd, cusp class $d$, width $2w_d$ on $\Gamma_0(2M)$) with multiplier $\frac{2w_d}{2w_d} = 1$. Hence
  $$\operatorname{ord}_d(U_2 f) \ge \min\!\bigl(\operatorname{ord}_d(f),\; \operatorname{ord}_{2d}(f)\bigr).$$
- If $2 \mid d$: since $\gcd(1 + d, 2d) = 1$, both $j = 0$ and $j = 1$ map $\infty$ to cusp class $2d$ (which has width $w_{2d}(2M) = w_d(M)$ for all even $d \mid M$), each with multiplier $1/2$. By integrality of cusp orders,
  $$\operatorname{ord}_d(U_2 f) \ge \left\lceil \frac{\operatorname{ord}_{2d}(f)}{2} \right\rceil.$$
(These multipliers match direct evaluation of $A^{-1} T_{d,j}$ for every $d \mid M$ and $j \in \{0,1\}$.) Applying this to $F$'s orders $\{1:-5,\; 2:1,\; 4:-1,\; 8:-1,\; 13:5,\; 26:-1,\; 52:1,\; 104:1\}$ on $\Gamma_0(104)$ yields
- $U_2 F$ on $\Gamma_0(52)$: $\{1:-5,\; 2:0,\; 4:0,\; 13:-1,\; 26:1,\; 52:1\}$,
- $L_0 = U_2(U_2 F)$ on $\Gamma_0(26)$: $\operatorname{ord}_{c_1}(L_0) \ge -5$, $\operatorname{ord}_{c_2}(L_0) \ge 0$, $\operatorname{ord}_{c_{13}}(L_0) \ge -1$, $\operatorname{ord}_{c_{26}}(L_0) \ge 1$.

**Cusp orders of $U_{13}$:** The curve $X_0(26)$ has four cusps, represented by $c_1 = 0$ (width $26$), $c_2 = 1/2$ (width $13$), $c_{13} = 1/13$ (width $2$), and $c_{26} = \infty$ (width $1$). We record the exact action of $U_{13}$ at these cusps for any $f \in M_0^!(\Gamma_0(26), \chi)$ ($\operatorname{cond}(\chi) \mid 13$):

- At $c_{26}$ ($\infty$, width $1$): $\tau \mapsto (\tau+j)/13$ maps $c_{26} \to c_{26}$ with local parameter $q \mapsto e^{2\pi i j/13} q^{1/13}$ for all $j$, so
  $$\operatorname{ord}_{c_{26}}(U_{13} f) \ge \left\lceil \frac{\operatorname{ord}_{c_{26}}(f)}{13} \right\rceil.$$
- At $c_{13}$ ($1/13$, width $2$): the Atkin–Lehner matrix $W_2 := \frac{1}{\sqrt{2}}\begin{pmatrix} 2 & -1 \\ 26 & -12 \end{pmatrix}$ ($\det = 1$, $W_2^2 = \begin{pmatrix} -11 & 5 \\ -130 & 59 \end{pmatrix} \in \Gamma_0(26)$, upper-triangular mod $13$) normalizes $\Gamma_0(26)$, preserves every Dirichlet character mod $13$, swaps the cusp pairs $c_{26} \leftrightarrow c_{13}$ and $c_1 \leftrightarrow c_2$ (indeed $W_2(\infty) = 1/13$ and $W_2(0) = 1/12 \sim_{\Gamma_0(26)} 1/2$), and commutes identically with $U_{13}$ on $M_0^!(\Gamma_0(26), \chi_{13})$ (checked across all $13$ cosets with $d(\gamma_j) \equiv 1 \pmod{13}$ in `checks/verify_proof_complete.py`, step [2]). Applying the $c_{26}$ inequality to $f|_0 W_2$ yields
  $$\operatorname{ord}_{c_{13}}(U_{13} f) \ge \left\lceil \frac{\operatorname{ord}_{c_{13}}(f)}{13} \right\rceil.$$
- At $c_1$ ($0$, width $26$): set $\tau = W_{26}(t) = -\frac{1}{26t}$ (local parameter $q_1 = e^{2\pi i t}$). For $j = 0$, $\frac{W_{26}(t)}{13} = W_{26}(13t)$ sends $q_1 \mapsto q_1^{13}$, contributing leading order $13\,\operatorname{ord}_{c_1}(f)$. For each $j \in \{1,\dots,12\}$, pick $b_j, d_j \in \mathbb{Z}$ with $j d_j - 13 b_j = 1$ and $d_j$ odd (if $d_j$ is even, replace $(b_j, d_j)$ by $(b_j + j, d_j + 13)$). Let $A_j := \begin{pmatrix} j & b_j \\ 13 & d_j \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ and $M_{13} := \begin{pmatrix} 1 & 0 \\ 13 & 1 \end{pmatrix}$ ($M_{13}(\infty) = c_{13}$, local parameter $q_{13} = e^{\pi i t}$). Since $2 \mid (1 - d_j)$, we have
  $$A_j M_{13}^{-1} = \begin{pmatrix} j - 13 b_j & b_j \\ 13(1 - d_j) & d_j \end{pmatrix} \in \Gamma_0(26),$$
  and
  $$A_j^{-1}\begin{pmatrix} 26j & -1 \\ 338 & 0 \end{pmatrix} = \begin{pmatrix} d_j & -b_j \\ -13 & j \end{pmatrix}\begin{pmatrix} 26j & -1 \\ 338 & 0 \end{pmatrix} = \begin{pmatrix} 26 & -d_j \\ 0 & 13 \end{pmatrix},$$
  so $M_{13}^{-1}(A_j M_{13}^{-1})^{-1}\!\left(\frac{W_{26}(t)+j}{13}\right) = 2t - \frac{d_j}{13}$. Because $f$ transforms by a root of unity under $A_j M_{13}^{-1} \in \Gamma_0(26)$ and $q_{13}\!\left(2t - \frac{d_j}{13}\right) = e^{-\pi i d_j / 13} q_1$, each term with $j \in \{1,\dots,12\}$ contributes order $\ge \operatorname{ord}_{c_{13}}(f)$ in $q_1$. Therefore
  $$\operatorname{ord}_{c_1}(U_{13} f) \ge \min\!\bigl(13\,\operatorname{ord}_{c_1}(f),\; \operatorname{ord}_{c_{13}}(f)\bigr).$$
- At $c_2$ ($1/2$, width $13$): applying the $c_1$ inequality to $f|_0 W_2$ gives
  $$\operatorname{ord}_{c_2}(U_{13} f) \ge \min\!\bigl(13\,\operatorname{ord}_{c_2}(f),\; \operatorname{ord}_{c_{26}}(f)\bigr).$$
- On $\Gamma_0(13)$ (cusps $c_0 = 0$ of width $13$ and $c_\infty = \infty$ of width $1$), the same calculation gives
  $$\operatorname{ord}_{c_\infty}(U_{13} f) \ge \left\lceil \frac{\operatorname{ord}_{c_\infty}(f)}{13} \right\rceil, \qquad \operatorname{ord}_{c_0}(U_{13} f) \ge \min\!\bigl(13\,\operatorname{ord}_{c_0}(f),\; \operatorname{ord}_{c_\infty}(f)\bigr).$$

---

### Step 3. Modular generators $a, b, y$, the curve $M(a, b) = 0$, and the Eisenstein ratio $\Psi(\tau)$

Define the weight-$0$ $\eta$-quotients on $\Gamma_0(26)$ (with trivial character):
$$a(\tau) := \left(\frac{\eta(13\tau)}{\eta(\tau)}\right)^2 = q \frac{f_{13}^2}{f_1^2}, \qquad b(\tau) := a(2\tau) = \left(\frac{\eta(26\tau)}{\eta(2\tau)}\right)^2 = q^2 \frac{f_{26}^2}{f_2^2}, \qquad y(\tau) := \frac{b(\tau)^2}{a(\tau)} = q^3 \frac{f_1^2 f_{26}^4}{f_2^4 f_{13}^2}.$$
By Ligozat's formula, they are nonvanishing and holomorphic on $\mathbb{H}$, with exact divisors on $X_0(26)$:
$$\operatorname{div}(a) = -2(c_1) - (c_2) + 2(c_{13}) + (c_{26}), \qquad \operatorname{div}(b) = -(c_1) - 2(c_2) + (c_{13}) + 2(c_{26}), \qquad \operatorname{div}(y) = -3(c_2) + 3(c_{26}).$$
On $X_0(13)$, $\operatorname{div}(a) = -(c_0) + (c_\infty)$, so $a$ is a Hauptmodul of the genus-$0$ curve $X_0(13)$.

Define the modular curve polynomial
$$M(a, b) := a^3 + b^3 - ab - 4ab(a + b) - 13 a^2 b^2.$$
The function $M(a(\tau), b(\tau)) \in M_0^!(\Gamma_0(26))$ is holomorphic on $\mathbb{H} \cup \{c_{13}, c_{26}\}$, with pole orders at most $9$ at $c_1$ and at most $9$ at $c_2$ (total non-$\infty$ pole order $\le 18$). Direct exact integer verification shows its $q$-expansion vanishes through $q^{144}$ (`checks/verify_proof_complete.py`, step [3]). By the valence formula on $X_0(26)$, **$M(a, b) \equiv 0$ identically**. Dividing by $a b$ and writing $x := a^2/b$ yields
$$b^2 = a y, \qquad x + y = 1 + 4a + 4b + 13ab.$$

Next, define the three holomorphic weight-$2$ Eisenstein series on $\Gamma_0(13)$:
$$E_{2,13}(\tau) := \frac{13 E_2(13\tau) - E_2(\tau)}{12} = 1 + 2\sum_{n \ge 1}\bigl(\sigma_1(n) - 13\sigma_1(n/13)\bigr) q^n \in M_2(\Gamma_0(13), 1),$$
$$E_2^{1,\chi_{13}}(\tau) := 1 - \sum_{n \ge 1}\left(\sum_{d \mid n} \chi_{13}(d) d\right) q^n \in M_2(\Gamma_0(13), \chi_{13}),$$
$$E_2^{\chi_{13},1}(\tau) := \sum_{n \ge 1}\left(\sum_{d \mid n} \chi_{13}(n/d) d\right) q^n \in M_2(\Gamma_0(13), \chi_{13}).$$
(Here $2/L(-1, \chi_{13}) = -4/B_{2,\chi_{13}} = -4/4 = -1$.) Using the determinant-normalized weight-$2$ slash $(f|_2 \gamma)(\tau) := \det(\gamma)(c\tau + d)^{-2} f(\gamma\tau)$, the Atkin–Lehner involution $W_{13} = \begin{pmatrix} 0 & -1 \\ 13 & 0 \end{pmatrix}$ maps $E_2^{1,\chi_{13}}$ to a nonzero multiple of $E_2^{\chi_{13},1}$ (specifically $E_2^{1,\chi_{13}}|_2 W_{13} = -\sqrt{13}\, E_2^{\chi_{13},1}$, e.g. Miyake, *Modular Forms*, Theorem 7.2.12, and checked numerically in `checks/verify_proof_complete.py`, step [3]). Thus $\operatorname{ord}_{c_0}(E_2^{1,\chi_{13}}) = \operatorname{ord}_{c_\infty}(E_2^{\chi_{13},1}) = 1$ (since $[q^1] E_2^{\chi_{13},1} = 1$). Since $\operatorname{div}(a) = -(c_0) + (c_\infty)$ on $X_0(13)$, the product $a E_2^{1,\chi_{13}} \in M_2(\Gamma_0(13), \chi_{13})$ is **holomorphic on all of $X_0(13)$**, and so is
$$E_{2,13}^2 - \bigl((E_2^{1,\chi_{13}})^2 + 6 E_2^{1,\chi_{13}} E_2^{\chi_{13},1} + 13 (E_2^{\chi_{13},1})^2\bigr) \in M_4(\Gamma_0(13), 1).$$
The Sturm bound on $\Gamma_0(13)$ is $\frac{k}{12}[\mathrm{SL}_2(\mathbb{Z}):\Gamma_0(13)] = \frac{14k}{12}$, which is $< 3$ for $k=2$ and $< 5$ for $k=4$. Exact integer verification through $q^{144}$ (`checks/verify_proof_complete.py`, step [3]) proves
$$E_2^{\chi_{13},1}(\tau) = a(\tau) E_2^{1,\chi_{13}}(\tau), \qquad E_{2,13}(\tau)^2 = \bigl(1 + 6a(\tau) + 13a(\tau)^2\bigr) E_2^{1,\chi_{13}}(\tau)^2.$$

Define
$$\Psi(\tau) := \frac{E_{2,13}(\tau)}{E_2^{1,\chi_{13}}(\tau)} \in M_0^!(\Gamma_0(13), \chi_{13}) \subset M_0^!(\Gamma_0(26), \chi_{13}).$$
Then $\Psi(\tau) \in 1 + q\mathbb{Z}[\![q]\!]$ is a unit in $\mathbb{Z}[\![q]\!]$ (hence in $\mathbb{Z}_{13}[\![q]\!]$), and $\Psi(\tau)^2 = 1 + 6a(\tau) + 13a(\tau)^2$.

**Divisor of $\Psi$ on $\mathbb{H}$:** The curve $\Gamma_0(13)$ has index $14$, $\nu_2 = 2$ (order-$2$ elliptic points represented by $z_1 = \frac{-5+i}{26}$ and $z_2 = \frac{5+i}{26}$), $\nu_3 = 2$ (order-$3$ elliptic points $\rho_1 = \frac{-7+i\sqrt{3}}{26}$, $\rho_2 = \frac{7+i\sqrt{3}}{26}$), and $\nu_\infty = 2$ ($c_0, c_\infty$). The weight-$2$ valence formula gives total orbifold divisor degree $\frac{2}{12}\cdot 14 = \frac{7}{3}$.
- For $E_2^{1,\chi_{13}}$: $\operatorname{ord}_{c_\infty} = 0$, $\operatorname{ord}_{c_0} \ge 1$. At each $\rho_i$, the stabilizer has trace $\pm 1$ and lower-right entry $d \equiv \pm 4 \pmod{13}$ with $\chi_{13}(4) = +1$, while the automorphy factor squared is $e^{\pm 2\pi i/3} \ne 1$; thus $\operatorname{ord}_{\rho_i}(E_2^{1,\chi_{13}}) \equiv 2 \pmod 3$ in $\tau$ (orbifold order $\ge 2/3$). Since $1 + \frac{2}{3} + \frac{2}{3} = \frac{7}{3}$, these account for **all** zeros of $E_2^{1,\chi_{13}}$: $\operatorname{ord}_{c_0} = 1$, $\operatorname{ord}_{\rho_1} = \operatorname{ord}_{\rho_2} = 2$ (in $\tau$), and $E_2^{1,\chi_{13}}$ is nonvanishing everywhere else on $\mathbb{H}$.
- For $E_{2,13}$ (trivial character): under the same normalized slash, $E_{2,13}|_2 W_{13} = -E_{2,13}$, so $\operatorname{ord}_{c_0} = \operatorname{ord}_{c_\infty} = 0$. At each $\rho_i$ the automorphy factor squared forces orbifold order $\ge 2/3$ ($\operatorname{ord}_{\rho_i} \ge 2$ in $\tau$); at each $z_i$ it equals $-1$, forcing orbifold order $\ge 1/2$ ($\operatorname{ord}_{z_i} \ge 1$ in $\tau$). Since $\frac{2}{3} + \frac{2}{3} + \frac{1}{2} + \frac{1}{2} = \frac{7}{3}$, we have **exact** orders $\operatorname{ord}_{\rho_1} = \operatorname{ord}_{\rho_2} = 2$ and $\operatorname{ord}_{z_1} = \operatorname{ord}_{z_2} = 1$ (in $\tau$), and $E_{2,13}$ is nonvanishing everywhere else on $\mathbb{H}$. (Note that $a(z_1) = \overline{a(z_2)}$ and $a(\rho_1) = \overline{a(\rho_2)}$ are distinct, confirming $z_1 \not\sim z_2$ and $\rho_1 \not\sim \rho_2$ modulo $\Gamma_0(13)$.)

Taking the quotient $\Psi = E_{2,13} / E_2^{1,\chi_{13}}$, the double zeros at $\rho_1, \rho_2$ cancel completely. Therefore:
1. **$\Psi(\tau)$ is holomorphic on all of $\mathbb{H}$**, with $\operatorname{ord}_{c_\infty}(\Psi) = 0$ and $\operatorname{ord}_{c_0}(\Psi) = -1$ on $\Gamma_0(13)$ (hence $\operatorname{ord}_{c_{26}}(\Psi) = \operatorname{ord}_{c_{13}}(\Psi) = 0$, $\operatorname{ord}_{c_2}(\Psi) = -1$, $\operatorname{ord}_{c_1}(\Psi) = -2$ on $\Gamma_0(26)$).
2. **The only zeros of $\Psi(\tau)$ on $\mathbb{H}$ are simple zeros (in $\tau$, so $\Psi'(\tau_0) \ne 0$) at the $\Gamma_0(13)$-orbits of $z_1$ and $z_2$.**
3. Since $\Psi(\tau)^2 = 1 + 6a(\tau) + 13a(\tau)^2$, the set $\{a(z_1), a(z_2)\}$ equals $\bigl\{\frac{-3-2i}{13}, \frac{-3+2i}{13}\bigr\}$, the two roots of $1 + 6a + 13a^2 = 0$.

On $\Gamma_0(26)$, $\Gamma_0(26) \subset \Gamma_0(13)$ has index $3$. The point $z_1 = \frac{-5+i}{26}$ is an order-$2$ elliptic point of $\Gamma_0(26)$ (stabilizer $\begin{pmatrix} 5 & 1 \\ -26 & -5 \end{pmatrix} \in \Gamma_0(26)$), and $w_2 := 2z_1 = \frac{-5+i}{13}$ satisfies $\begin{pmatrix} -3 & -1 \\ 13 & 4 \end{pmatrix} w_2 = z_1$ with $\begin{pmatrix} -3 & -1 \\ 13 & 4 \end{pmatrix} \in \Gamma_0(13)$, so $a(w_2) = a(z_1)$. Moreover, $w_2$ is **not** elliptic on $\Gamma_0(26)$ (its $\Gamma_0(13)$-stabilizer $\pm\begin{pmatrix} 5 & 2 \\ -13 & -5 \end{pmatrix}$ does not lie in $\Gamma_0(26)$). Thus the degree-$3$ cover $X_0(26) \to X_0(13)$ has fiber $\{z_1, w_2\}$ over $a(z_1)$ with ramification indices $e(z_1) = 1$ and $e(w_2) = 2$.

Writing $\alpha_0 := a(z_1) \in \bigl\{\frac{-3-2i}{13}, \frac{-3+2i}{13}\bigr\}$, using $13\alpha_0^2 = -1 - 6\alpha_0$ we factor
$$M(\alpha_0, b) = b^3 + (1 + 2\alpha_0)b^2 - (\alpha_0 + 4\alpha_0^2)b + \alpha_0^3 = (b - \alpha_0)\bigl(b - \beta_0\bigr)^2, \qquad \beta_0 := -\frac{1 + 3\alpha_0}{2}.$$
Note that $b \notin \mathbb{C}(a)$ (since $\operatorname{ord}_{c_1}(b) = -1, \operatorname{ord}_{c_2}(b) = -2$ whereas $\operatorname{ord}_{c_1} = 2\,\operatorname{ord}_{c_2}$ on $\mathbb{C}(a)$) and $[\mathbb{C}(X_0(26)):\mathbb{C}(a)] = 3$ is prime; thus $\mathbb{C}(a, b) = \mathbb{C}(X_0(26))$ and $M(a, b)$ is the minimal polynomial of $b$ over $\mathbb{C}(a)$. Hence $\prod_{p \in a^{-1}(\alpha_0)} (b - b(p))^{e(p)} = M(\alpha_0, b) = (b - \alpha_0)(b - \beta_0)^2$. Since $b(z_1) = a(2z_1) = a(w_2) = \alpha_0$ and $e(z_1) = 1$, $e(w_2) = 2$, this forces $b(w_2) = \beta_0$.
Thus on $X_0(26)$ the exact point pairs $(a, b)$ where $\Psi = 0$ are
$$P_1 := (\alpha_0, \alpha_0) \;\; (\text{at } z_1), \qquad P_2 := (\alpha_0, \beta_0) \;\; (\text{at } w_2),$$
together with their complex conjugates $\overline{P_1}, \overline{P_2}$.

---

### Step 4. Exact $X_0(13)$ modular equation and denominator polynomial $S(a)$

Define the integer vector
$$(c_1, \dots, c_{12}) := (2, 25, 196, 1064, 4180, 12086, 25660, 39182, 41140, 27272, 9604, 1165)$$
and the polynomials
$$f_k(a) := \sum_{i=0}^{k-1} c_{k-i} 13^{i+1} a^i + 13^k a^k \in \mathbb{Z}[a] \qquad (1 \le k \le 12).$$
Set
$$P_2(a, X) := a - X^{13} + \sum_{k=1}^{12} a f_k(a) X^k \in \mathbb{Z}[a, X].$$
For each $1 \le k \le 13$, the power sum $p_k(\tau) := \sum_{j=0}^{12} a\!\left(\frac{\tau+j}{13}\right)^{-k} = 13 (U_{13} a^{-k})(\tau)$ lies in $M_0^!(\Gamma_0(13))$ with $\operatorname{ord}_{c_0} \ge -k$ and $\operatorname{ord}_{c_\infty} \ge 0$ (for $k \le 12$) or $-1$ (for $k = 13$). Hence $p_k$ is a polynomial in $a$ (plus $13/a$ for $k = 13$) of degree $\le k$, verified exactly over $\mathbb{Z}$ past the valence bound $k \le 13$ (`checks/verify_proof_complete.py`, step [4]). By Newton's identities, the elementary symmetric polynomials $e_1, \dots, e_{13}$ of $\{r_j := a((\tau+j)/13)^{-1}\}_{j=0}^{12}$ satisfy $e_{13} = 1/a$ and $(-1)^k a e_k(a) = a f_k(a)$ for $1 \le k \le 12$. Multiplying $\prod_{j=0}^{12}(r_j - X^{-1}) = 0$ by $-a X^{13}$ gives
$$-a X^{13}\prod_{j=0}^{12}(r_j - X^{-1}) = \sum_{k=0}^{13} (-1)^k a e_k(a) X^k = a - X^{13} + \sum_{k=1}^{12} a f_k(a) X^k = P_2(a, X),$$
yielding the **exact identity**
$$P_2\!\left(a(\tau),\, a\!\left(\frac{\tau+j}{13}\right)\right) = 0 \qquad \text{for all } \tau \in \mathbb{H},\; j \in \{0,\dots,12\}.$$
In particular, for any $\tau \in \mathbb{H}$, the multiset $\bigl\{a\!\left(\frac{\tau+j}{13}\right) : 0 \le j \le 12\bigr\}$ equals the multiset of $13$ roots of $P_2(a(\tau), X) = 0$.

Exact verification in $\mathbb{Q}(i)$ (`checks/verify_proof_complete.py`, step [4]) establishes for $\alpha_0 = \frac{-3-2i}{13}$ (and hence by conjugation also for $\overline{\alpha_0}$):
$$P_2(\alpha_0, \alpha_0) = 0, \qquad \frac{\partial P_2}{\partial X}(\alpha_0, \alpha_0) \ne 0, \qquad P_2(\alpha_0, \overline{\alpha_0}) \ne 0.$$
Therefore, for any $\tau_0 \in \{z_1, w_2\}$ (where $a(\tau_0) = \alpha_0$), **there is a unique $j_0 \in \{0,\dots,12\}$ with $\Psi\!\left(\frac{\tau_0 + j_0}{13}\right) = 0$**, and it satisfies $a\!\left(\frac{\tau_0 + j_0}{13}\right) = \alpha_0$.

Now define the degree-$6$ polynomial
$$S(a) := 1 - 38(13a) - 122(13a)^2 - 108(13a)^3 - 46(13a)^4 - 10(13a)^5 - (13a)^6 \in 1 + 13a\,\mathbb{Z}[13a].$$
Exact polynomial arithmetic over $\mathbb{Z}$ (`checks/verify_proof_complete.py`, step [5]) proves
$$N(a) := 13^{26} P_2\!\left(a, \tfrac{-3-2i}{13}\right) P_2\!\left(a, \tfrac{-3+2i}{13}\right) = 13^{13}\,(1 + 6a + 13a^2)\, S(a)^4.$$
Thus every zero of $\Psi\!\left(\frac{\tau+j}{13}\right)$ on $\mathbb{H}$ with $1 + 6a(\tau) + 13a(\tau)^2 \ne 0$ satisfies $S(a(\tau)) = 0$!

---

### Step 5. The operator $T$, the ring $\mathcal{R}$, and the exact eigenfunctionals (Lemma 1)

Consider the closed rank-$3$ free $\mathbb{Z}[a]$-algebra
$$\mathcal{R} := \mathbb{Z}[a] \oplus b\,\mathbb{Z}[a] \oplus y\,\mathbb{Z}[a] \subset M_0^!(\Gamma_0(26)),$$
(closed because $b^2 = ay$ and $by = -a^2 + (1+4a)b + a(4+13a)y$, $y^2 = -ab + (1+4a)y + (4+13a)by$), and its ideal of functions vanishing at both $c_{13}$ and $c_{26}$:
$$\mathcal{M} := \bigoplus_{i \ge 1} \mathbb{Z}\,a^i \;\oplus\; \bigoplus_{i \ge 0} \mathbb{Z}\,b a^i \;\oplus\; \bigoplus_{i \ge 1} \mathbb{Z}\,y a^i = \{f \in \mathcal{R} : \operatorname{ord}_{c_{13}}(f) \ge 1,\; \operatorname{ord}_{c_{26}}(f) \ge 1\}.$$
Denote the $\mathbb{Z}$-basis of $\mathcal{M}$ by $\mathcal{B} := \{a^i : i \ge 1\} \cup \{b a^i : i \ge 0\} \cup \{y a^i : i \ge 1\}$, and define the degree and staircase exponent:
$$d(a^i) := i, \qquad d(ba^i) := i + 1, \qquad d(ya^i) := i + 1, \qquad \pi(d) := \left\lfloor \frac{d - 1}{2} \right\rfloor.$$
Define the linear operator
$$(Tf)(\tau) := \Psi(\tau) \cdot U_{13}\!\left(\frac{f(\tau)}{\Psi(\tau)}\right) = \frac{1}{13}\sum_{j=0}^{12} f\!\left(\frac{\tau+j}{13}\right) \frac{\Psi(\tau)}{\Psi\!\left(\frac{\tau+j}{13}\right)},$$
and $\widetilde{T}(f) := S(a) \cdot T(f)$. Since $\Psi \in 1 + q\mathbb{Z}[\![q]\!]$ is a unit in $\mathbb{Z}[\![q]\!]$ and $S(a) \in \mathbb{Z}[\![q]\!]$, both $T$ and $\widetilde{T}$ preserve the ring of integral formal $q$-series $\mathbb{Z}[\![q]\!]$. However, **bare $T$ does not in general preserve weakly holomorphic modular forms $M_0^!(\Gamma_0(26))$**: its modular-function output can have poles on $\mathbb{H}$ wherever $\Psi\!\left(\frac{\tau+j}{13}\right) = 0$ while $\Psi(\tau) \ne 0$. Indeed, computing directly from the exact $q$-series (`checks/verify_proof_complete.py`, step [5b]) gives
$$T(1) = \Psi(\tau)\,U_{13}\!\left(\frac{1}{\Psi(\tau)}\right) = 1 + 784q + 417204q^2 + 223467472q^3 + \cdots.$$
If $T(1)$ were holomorphic on $\mathbb{H}$, its cusp bounds on $\Gamma_0(13)$ ($\operatorname{ord}_{c_\infty}(T(1)) \ge 0$ and $\operatorname{ord}_{c_0}(T(1)) \ge -1$ by Step 2) would force $T(1) = 1 + 784\,a(\tau) = 1 + 784q + 1568q^2 + \cdots$ (since $a(q) = q + 2q^2 + 5q^3 + \cdots$), giving $[q^2]T(1) = 1568 \ne 417204$. It is the pole-cleared operator $\widetilde{T} = S(a)T$ that preserves $M_0^!(\Gamma_0(26))$ (and $M_0^!(\Gamma_0(13))$); this is proved in Step 6 immediately below after establishing why every pole on $\mathbb{H}$ cancels.

**Lemma 1 (Exact Eigenfunctionals).** *For every $f \in \mathcal{R}$, the meromorphic modular function $Tf$ is holomorphic specifically at $z_1$ and $w_2$ and satisfies*
$$(Tf)(z_1) = -\alpha_0^2 \, f(z_1), \qquad (Tf)(w_2) = -\alpha_0^2 \, f(w_2).$$
*In particular, once Lemma 2 (proved independently below) shows $\widetilde{T}f \in \mathcal{M} \subset \mathcal{R}$ for all $f \in \mathcal{M}$, we have the algebraic identity $(\widetilde{T}f)(P_i) = -S(\alpha_0)\alpha_0^2 f(P_i)$ ($i = 1, 2$) for every $f \in \mathcal{M}$, so $f(P_1) = f(P_2) = 0$ implies $(\widetilde{T}f)(P_1) = (\widetilde{T}f)(P_2) = 0$ (under the fixed embedding $\mathbb{Q}(\alpha_0) \hookrightarrow \mathbb{Q}_{13}$ sending $\alpha_0$ to the unique root $a_* \in \mathbb{Z}_{13}$ of $1 + 6a + 13a^2 = 0$ with $a_* \equiv 2 \pmod{13}$).*

*Proof.* Let $\tau_0 \in \{z_1, w_2\}$. By Step 3, $\Psi(\tau_0) = 0$ and $\Psi'(\tau_0) \ne 0$. By Step 4, there is a unique $j_0 \in \{0,\dots,12\}$ such that $\Psi\!\left(\frac{\tau_0 + j_0}{13}\right) = 0$. All terms with $j \ne j_0$ therefore vanish at $\tau = \tau_0$.

- For $\tau_0 = z_1 = \frac{-5+i}{26}$: take $j_0 = 4$ and $\gamma_1 := \begin{pmatrix} 17 & -5 \\ -78 & 23 \end{pmatrix} \in \Gamma_0(26)$ ($\det = 391 - 390 = 1$, $\chi_{13}(23) = \chi_{13}(10) = +1$). Direct calculation in $\mathbb{Q}(i)$ verifies $\gamma_1\!\left(\frac{z_1 + 4}{13}\right) = z_1$. Writing $\tau_j := \frac{\tau+j_0}{13}$, we have $\Psi(\tau_j) = \chi_{13}(d)\Psi(\gamma_1\tau_j)$ and $\frac{d}{d\tau}(\gamma_1\tau_j) = \frac{1}{13(c\tau_j + d)^2}$. Since $f$ is holomorphic on $\mathbb{H}$ and $\Gamma_0(26)$-invariant, L'Hôpital's rule gives
  $$(Tf)(z_1) = \frac{1}{13} f(z_1) \lim_{\tau \to z_1} \frac{\Psi(\tau)}{\chi_{13}(23)\Psi(\gamma_1\tau_j)} = \chi_{13}(23)\bigl(-78\tfrac{z_1+4}{13} + 23\bigr)^2 f(z_1).$$
  Direct evaluation in $\mathbb{Q}(i)$ gives $-78\frac{z_1+4}{13} + 23 = \frac{2 - 3i}{13}$, whose square is $\frac{-5 - 12i}{169} = -\left(\frac{-3-2i}{13}\right)^2 = -\alpha_0^2$.

- For $\tau_0 = w_2 = \frac{-5+i}{13}$: take $j_0 = 8$ and $\gamma_2 := \begin{pmatrix} -7 & 4 \\ 26 & -15 \end{pmatrix} \in \Gamma_0(26)$ ($\det = 105 - 104 = 1$, $\chi_{13}(-15) = \chi_{13}(11) = -1$). Direct calculation in $\mathbb{Q}(i)$ verifies $\gamma_2\!\left(\frac{w_2 + 8}{13}\right) = w_2$, and
  $$\chi_{13}(-15)\bigl(26\tfrac{w_2+8}{13} - 15\bigr)^2 = (-1)\bigl(2w_2 + 1\bigr)^2 = (-1)\left(\frac{3 + 2i}{13}\right)^2 = \frac{-5 - 12i}{169} = -\alpha_0^2.$$

*(Note: if $\alpha_0 = \frac{-3+2i}{13}$, take the reflected points $-\overline{z_1} = \frac{5+i}{26}$ and $-\overline{w_2} = \frac{5+i}{13}$ in $\mathbb{H}$, since $a(-\overline{\tau}) = \overline{a(\tau)}$; the algebraic relation in $\mathbb{Q}[a]/(1+6a+13a^2)$ is identical since $1+6a+13a^2$ is irreducible over $\mathbb{Q}$.)* $\square$

---

### Step 6. Exact $13$-adic staircase for $\widetilde{T} = S(a) T$ on $\mathcal{M}$ (Lemma 2)

Define $\delta(a) := \delta(b) := 0$ and $\delta(h) := 1$ for all $h \in \mathcal{B} \setminus \{a, b\}$.

**Lemma 2.** *For every $g \in \mathcal{B}$, $\widetilde{T}(g)$ is a finite $\mathbb{Z}$-linear combination $\widetilde{T}(g) = \sum_{h \in \mathcal{B}} \tilde c_{g,h} h \in \mathcal{M}$, and every coefficient satisfies*
$$\pi(d(g)) + v_{13}(\tilde c_{g,h}) \ge \pi(d(h)) + \delta(h).$$

*Proof.* First, for any $g \in \mathcal{R}$ and any $j \in \mathbb{Z}$, the exact $X_0(13)$ modular equation $P_2(a(\tau), a((\tau+j)/13)) = 0$ gives the recurrence
$$\widetilde{T}(a^{j+13} g_0) = a\,\widetilde{T}(a^j g_0) + \sum_{k=1}^{12} a f_k(a)\,\widetilde{T}(a^{j+k} g_0) \qquad (g_0 \in \{1, b, y\}).$$

**Part 1 (Weak holomorphicity of $\widetilde{T} = S(a)T$ and 39 exact-$\mathbb{Z}$ base cases):**
First observe that for any $g \in M_0^!(\Gamma_0(26))$ (holomorphic on $\mathbb{H}$), the pole-cleared function $\widetilde{T}(g) = S(a) T(g)$ is **weakly holomorphic on all of $\mathbb{H}$**, i.e., $\widetilde{T}(g) \in M_0^!(\Gamma_0(26))$ (and if $g \in M_0^!(\Gamma_0(13))$, then $\widetilde{T}(g) \in M_0^!(\Gamma_0(13))$ since $S(a) \in \mathbb{Z}[a]$ is $\Gamma_0(13)$-invariant):
- Modularity follows because $g/\Psi$ is a meromorphic weight-$0$ modular function for $\Gamma_0(26)$ with character $\chi_{13}$ (it can have poles on $\mathbb{H}$ at the zeros of $\Psi$), $U_{13}$ preserves the $\Gamma_0(26)$-transformation law with character $\chi_{13}$ (Step 1), multiplying by $\Psi \in M_0^!(\Gamma_0(13), \chi_{13})$ cancels $\chi_{13}$ (since $\chi_{13}^2 = 1$), and $S(a) \in \mathbb{Z}[a]$ is $\Gamma_0(13)$-invariant.
- At any $\tau_0 \in \mathbb{H}$ with $\Psi(\tau_0) = 0$, Step 4 gives a unique $j_0 \in \{0,\dots,12\}$ with $\Psi\!\left(\frac{\tau_0+j_0}{13}\right) = 0$, and both zeros are simple in $\tau$ (Step 3), so writing $\tau_{j_0} := \frac{\tau+j_0}{13}$ with $\tau$ varying, the ratio $\Psi(\tau)/\Psi\!\left(\frac{\tau+j_0}{13}\right)$ has a removable singularity and extends holomorphically across $\tau_0$ (while every term with $j \ne j_0$ vanishes at $\tau_0$).
- At any $\tau_0 \in \mathbb{H}$ with $\Psi(\tau_0) \ne 0$ and $\Psi\!\left(\frac{\tau_0+j}{13}\right) = 0$ for some $j$, we have $1 + 6a(\tau_0) + 13a(\tau_0)^2 \ne 0$ while $P_2\!\left(a(\tau_0), a\!\left(\frac{\tau_0+j}{13}\right)\right) = 0$ forces $N(a(\tau_0)) = 0$ (Step 4), hence $S(a(\tau_0)) = 0$. Since $\Psi\!\left(\frac{\tau+j}{13}\right)$ has only a simple zero in $\tau$ at $\tau_0$, the factor $S(a(\tau))$ cancels the simple pole of $1/\Psi\!\left(\frac{\tau+j}{13}\right)$ at $\tau_0$.

Every valence-formula check below is applied strictly to the **pole-cleared** functions $S(a) T(a^{-k})$ and $a S(a) T(g_0 a^{-k})$, never to bare $T$. Using `checks/verify_proof_complete.py` (steps [4], [6], [7]), we certify **exactly over $\mathbb{Z}$** (zero modular heuristics) with `M_check = 145`:
1. For $g_0 = 1$ and $k \in \{0, 1, \dots, 12\}$: since $S(a) T(a^{-k}) \in M_0^!(\Gamma_0(13))$ is holomorphic on $\mathbb{H}$, Step 2 (applied to the cusp expansions of the meromorphic modular function $T(a^{-k})$, plus $\operatorname{ord}_{c_0}(S(a)) = -6$, $\operatorname{ord}_{c_\infty}(S(a)) = 0$) gives $\operatorname{ord}_{c_\infty} \ge 0$ and $\operatorname{ord}_{c_0} \ge -(k+7) \ge -19$. Thus $S(a) T(a^{-k})$ is a polynomial in $a$ of degree $\le 19$, verified exactly through $q^{144}$ (`max_ST1 <= 19 < 145`). Applying the exact recurrence yields $\widetilde{T}(a^j) \in \mathbb{Z}[a] \cap \mathcal{M}$ for all $1 \le j \le 13$.
2. For $g_0 = b$, $k \in \{0, \dots, 12\}$ and $g_0 = y$, $k \in \{1, \dots, 13\}$: the pole-cleared function $a S(a) T(g_0 a^{-k})$ lies in $M_0^!(\Gamma_0(26))$, is holomorphic on $\mathbb{H} \cup \{c_{13}, c_{26}\}$, and has exact cusp-order bounds (Step 2, plus $\operatorname{ord}_{c_1}(aS(a)) = -14$, $\operatorname{ord}_{c_2}(aS(a)) = -7$) bounded programmatically in `checks/verify_proof_complete.py` (all strictly $< 145$, including both LHS cusp bounds and RHS degrees in $\mathcal{R}$). Each identity is found by CRT and **verified exactly over $\mathbb{Z}$** term-by-term through $q^{144}$. By the valence formula on $X_0(26)$, all $26$ identities hold identically. Applying the exact recurrence yields $a\widetilde{T}(b a^j)$ ($0 \le j \le 12$) and $a\widetilde{T}(y a^j)$ ($1 \le j \le 13$) exactly in $\mathcal{R}$. Direct inspection confirms exact divisibility by $a$ and vanishing of the $a^0, y a^0$ terms, giving $\widetilde{T}(g) \in \mathcal{M}$ for all $39$ base cases
$$\mathcal{B}_0 := \{a^j : 1 \le j \le 13\} \cup \{ba^j : 0 \le j \le 12\} \cup \{ya^j : 1 \le j \le 13\}.$$
Checking every single nonzero integer coefficient across all $39$ base cases gives **zero violations** of $\pi(d(g)) + v_{13}(\tilde c_{g,h}) \ge \pi(d(h)) + \delta(h)$.

**Part 2 (Induction on $j$ via the exact $X_0(13)$ recurrence):**
Assume the claim holds for $a^j g_0, \dots, a^{j+12} g_0$ (with $g_0 \in \{1, b, y\}$, $j \ge 1$ for $g_0 \in \{1, y\}$ and $j \ge 0$ for $g_0 = b$). Let $d_0 := d(a^j g_0)$ so $d(a^{j+13} g_0) = d_0 + 13$.
Since multiplication by $a$ maps $\mathcal{B} \to \mathcal{B}$ and increases $d$ by $+1$, consider each term on the right-hand side of
$$\widetilde{T}(a^{j+13} g_0) = a\,\widetilde{T}(a^j g_0) + \sum_{k=1}^{12} a f_k(a)\,\widetilde{T}(a^{j+k} g_0).$$
Every term clearly lies in $\mathcal{M}$. Take any basis element $h' \in \mathcal{B}$ with $d' = d(h')$ occurring in $\widetilde{T}(a^{j+k} g_0)$ ($0 \le k \le 12$):
1. **From $a\,\widetilde{T}(a^j g_0)$ ($k=0$):** we get $h = a h'$ with $d(h) = d' + 1$ and $\delta(h) = 1$. Its valuation satisfies
   $$\pi(d_0 + 13) + v_{13}(\tilde c_{a^j g_0, h'}) \ge \bigl(\pi(d_0) + 6\bigr) + \bigl(\pi(d') + \delta(h') - \pi(d_0)\bigr) = \pi(d') + 6 + \delta(h') \ge \pi(d'+1) + 1.$$
2. **From a monomial $13^{r+1} a^{r+1}$ in $a f_k(a)$ ($1 \le k \le 12$, $0 \le r \le k-1$):** we get $h = a^{r+1} h'$ with $d(h) = d' + r + 1$ and $\delta(h) = 1$. Since $\pi(d_0 + 13) \ge \pi(d_0 + k)$, we have
   $$\pi(d_0 + 13) + (r + 1) + v_{13}(\tilde c_{a^{j+k} g_0, h'}) \ge \pi(d') + \delta(h') + r + 1.$$
   - If $h' \notin \{a, b\}$, then $\delta(h') = 1$ and $\pi(d') + r + 2 \ge \pi(d' + r + 1) + 1$ since $\pi(d'+m) - \pi(d') \le \lceil m/2 \rceil \le m$ for all $m \ge 1$.
   - If $h' \in \{a, b\}$, then $d' = 1$ (odd!) and $\delta(h') = 0$; we need $r + 1 \ge \lfloor (r + 1)/2 \rfloor + 1$, which holds for **every** $r \ge 0$!
3. **From the leading monomial $13^k a^{k+1}$ in $a f_k(a)$ ($1 \le k \le 12$):** we get $h = a^{k+1} h'$ with $d(h) = d' + k + 1$ and $\delta(h) = 1$. We need
   $$\pi(d') + \delta(h') + k \ge \pi(d' + k + 1) + 1 \iff k + \delta(h') - 1 \ge \pi(d' + k + 1) - \pi(d').$$
   - If $h' \notin \{a, b\}$, then $\delta(h') = 1$ and $\pi(d'+k+1) - \pi(d') \le \lceil (k+1)/2 \rceil \le k$ for all $k \ge 1$!
   - If $h' \in \{a, b\}$, then $d' = 1$ and $\delta(h') = 0$; we need $k - 1 \ge \lfloor (k + 1)/2 \rfloor$, which holds for all $k \ge 2$! For the single remaining case $k = 1, h' \in \{a, b\}$, we have $d' + k + 1 = 3$, $\pi(3) = 1$, and we use the extra $+1$ from $\pi(d_0 + 13) - \pi(d_0 + 1) = 6 \ge 1$!

Hence every term satisfies the required inequality, completing the induction for **all** $g \in \mathcal{B}$. $\square$

---

### Step 7. The invariant $13$-adic sublattice $\mathcal{S}$ and the induction on $k$

Work in the $13$-adic Banach completion $\mathcal{L}$ of the free $\mathbb{Z}_{13}$-module with basis $\{13^{\pi(d(g))} g : g \in \mathcal{B}\}$:
$$\mathcal{L} := \left\{\sum_{g \in \mathcal{B}} \alpha_g \cdot 13^{\pi(d(g))} g : \alpha_g \in \mathbb{Z}_{13},\;\; \alpha_g \to 0 \text{ as } d(g) \to \infty\right\} \subset \mathbb{Z}_{13}[\![q]\!].$$
Let $a_* \in \mathbb{Z}_{13}$ be the unique root of $1 + 6a + 13a^2 = 0$ with $a_* \equiv 2 \pmod{13}$ (by Hensel's lemma, since $1 + 6 \cdot 2 \equiv 0 \pmod{13}$ and $6 + 26 \cdot 2 \equiv 6 \not\equiv 0 \pmod{13}$), and let $b_{\mathrm{dbl}} := -\frac{1+3a_*}{2} \in \mathbb{Z}_{13}$ ($b_{\mathrm{dbl}} \equiv 3 \pmod{13}$).
Because $a_* \in \mathbb{Z}_{13}$ and $b_{\mathrm{dbl}} \in \mathbb{Z}_{13}$ and $a_*$ is a unit mod $13$, evaluation at $P_1 = (a_*, a_*)$ and $P_2 = (a_*, b_{\mathrm{dbl}})$ defines continuous $\mathbb{Z}_{13}$-linear functionals $\mathcal{L} \to \mathbb{Z}_{13}$ (restrictions of the $\mathbb{Z}_{13}$-algebra homomorphisms $\mathcal{R}\otimes_{\mathbb{Z}}\mathbb{Z}_{13} \to \mathbb{Z}_{13}$ sending $a^i \mapsto a_*^i$, $ba^i \mapsto b_{\mathrm{dbl}} a_*^i$, $ya^i \mapsto b_{\mathrm{dbl}}^2 a_*^{i-1}$ at $P_2$, and $a^i, ba^i, ya^i \mapsto a_*^i$ or $a_*^{i+1}$ at $P_1$). Set
$$\mathcal{S} := \bigl\{f \in \mathcal{L} : f(P_1) = 0 \text{ and } f(P_2) = 0\bigr\}.$$

**Proposition 1.** *Multiplication by $S(a)^{-1}$ is a continuous $\mathbb{Z}_{13}$-linear automorphism of $\mathcal{L}$ and of $\mathcal{S}$.*

*Proof.* Write $S(a) = 1 - R(a)$ where $R(a) = \sum_{r=1}^{6} \sigma_r (13a)^r$ with $\sigma_r \in \mathbb{Z}$. For any $g \in \mathcal{B}$ of degree $d$ and any $r \ge 1$,
$$(13a)^r \cdot 13^{\pi(d)} g = 13^{r + \pi(d) - \pi(d+r)} \cdot 13^{\pi(d+r)} (a^r g),$$
and $r + \pi(d) - \pi(d+r) \ge r - \lceil r/2 \rceil = \lfloor r/2 \rfloor \ge 0$ (in fact $\ge 1$ whenever $r \ge 2$). Hence $R(a)$ maps $\mathcal{L}$ into $\mathcal{L}$, and $R(a)^n$ maps every basis element $13^{\pi(d)} g$ into a combination of terms with $a$-degree increased by $m \ge n$, each carrying a factor $13^{\lfloor m/2 \rfloor} \to 0$ as $n \to \infty$. Thus $S(a)^{-1} = \sum_{n=0}^{\infty} R(a)^n$ converges in $\operatorname{End}_{\mathbb{Z}_{13}}(\mathcal{L})$. Since $S(a_*) \equiv 1 \pmod{13}$ is a unit in $\mathbb{Z}_{13}$, $(S(a)^{-1} f)(P_i) = S(a_*)^{-1} f(P_i) = 0$ for all $f \in \mathcal{S}$, so $S(a)^{-1}(\mathcal{S}) \subseteq \mathcal{S}$. $\square$

**Proposition 2.** *We have $T(\mathcal{S}) \subseteq 13 \cdot \mathcal{S}$.*

*Proof.* By Lemma 2, $\widetilde{T}$ extends continuously to a $\mathbb{Z}_{13}$-linear operator $\mathcal{L} \to \mathcal{L}$ such that for every $f \in \mathcal{L}$, writing $\widetilde{T}(f) = \sum_{h \in \mathcal{B}} \beta_h \cdot 13^{\pi(d(h))} h$ ($\beta_h \in \mathbb{Z}_{13}$), we have
$$13 \mid \beta_h \qquad \text{for all } h \in \mathcal{B} \setminus \{a, b\}.$$
Now assume $f \in \mathcal{S}$. By Lemma 1 and Lemma 2, the identity $(\widetilde{T}g)(P_i) = -S(a_*) a_*^2 g(P_i)$ ($i = 1, 2$) holds for all $g \in \mathcal{M}$, hence extends by $\mathbb{Z}_{13}$-linearity and continuity to all $g \in \mathcal{L}$. Specializing to $f \in \mathcal{S}$ gives $(\widetilde{T}f)(P_1) = (\widetilde{T}f)(P_2) = 0$. Reducing modulo $13$ and using $\pi(d(a)) = \pi(d(b)) = 0$, $a_* \equiv 2$, $b_{\mathrm{dbl}} \equiv 3 \pmod{13}$, we obtain
$$\begin{cases} 2\beta_a + 2\beta_b \equiv 0 \pmod{13}, \\ 2\beta_a + 3\beta_b \equiv 0 \pmod{13}. \end{cases}$$
Since $\det\begin{pmatrix} 2 & 2 \\ 2 & 3 \end{pmatrix} = 2 \not\equiv 0 \pmod{13}$, it follows that $13 \mid \beta_a$ and $13 \mid \beta_b$ as well. Hence $\widetilde{T}(f) \in 13\mathcal{L}$. Since $\widetilde{T}(f) \in \mathcal{S}$ and $13$ is not a zero-divisor in $\mathbb{Z}_{13}$, we have $\widetilde{T}(f) \in 13\mathcal{S}$.

We next confirm that $\widetilde{T}(f) = S(a) T(f)$ (and hence $T(f) = S(a)^{-1}\widetilde{T}(f)$) holds in $\mathbb{Z}_{13}[\![q]\!]$ for **every** $f \in \mathcal{L}$ (not merely finite sums): writing $f = \sum_{g \in \mathcal{B}} \alpha_g 13^{\pi(d(g))} g$ and $f_N := \sum_{d(g) \le N} \alpha_g 13^{\pi(d(g))} g \in \mathcal{M} \otimes_{\mathbb{Z}} \mathbb{Z}_{13}$, observe that $\operatorname{ord}_q(g) \ge d(g)$ for every $g \in \mathcal{B}$ (since $\operatorname{ord}_q(a^i) = i$, $\operatorname{ord}_q(ba^i) = i+2$, $\operatorname{ord}_q(ya^i) = i+3$). Since $\Psi, \Psi^{-1} \in 1 + q\mathbb{Z}[\![q]\!]$, for any fixed $m \ge 0$ the coefficient $[q^m]\bigl(S(a) T(f)\bigr)$ depends only on the coefficients of $f$ up to $q^{13m}$, so $[q^m](S(a) T(f)) = [q^m](S(a) T(f_N)) = [q^m]\widetilde{T}(f_N)$ for all $N \ge 13m$ (by $\mathbb{Z}_{13}$-linearity on $\mathcal{M} \otimes_{\mathbb{Z}} \mathbb{Z}_{13}$). On the other hand, $f_N \to f$ in $\mathcal{L}$, hence $\widetilde{T}(f_N) \to \widetilde{T}(f)$ in $\mathcal{L}$; since each functional $[q^m]: \mathcal{L} \to \mathbb{Z}_{13}$ is continuous ($13$-adically norm-nonincreasing, as $g \in \mathbb{Z}[\![q]\!]$ and $\pi(d(g)) \ge 0$), letting $N \to \infty$ gives $[q^m]\widetilde{T}(f) = [q^m](S(a) T(f))$ for all $m \ge 0$. Because $S(a) = 1 - R(a)$ with $R(a) \in 13q\mathbb{Z}[\![q]\!]$, the series $\sum_{n \ge 0} R(a)^n$ converges to $S(a)^{-1}$ in both $\operatorname{End}_{\mathbb{Z}_{13}}(\mathcal{L})$ and $\mathbb{Z}_{13}[\![q]\!]$, so by Proposition 1, $T(f) = S(a)^{-1}\widetilde{T}(f) \in 13 \cdot S(a)^{-1}(\mathcal{S}) \subseteq 13\mathcal{S}$ identically in $\mathbb{Z}_{13}[\![q]\!]$. $\square$

**Base case ($k = 1$):**
By Step 2, $L_0$ has cusp orders $\ge \{1:-5,\; 2:0,\; 13:-1,\; 26:1\}$ on $\Gamma_0(26)$, so $4 b L_0 \Psi$ has cusp orders $\ge \{1:-8,\; 2:-3,\; 13:0,\; 26:3\}$ (total non-$\infty$ pole order $\le 11$, and $\le 13 < 145$ including the RHS below), and $L_1 = U_{13} L_0$ has cusp orders $\ge \{1:-65,\; 2:0,\; 13:0,\; 26:1\}$, so $S(a)\cdot 4 L_1 \Psi$ has cusp orders $\ge \{1:-79,\; 2:-7,\; 13:0,\; 26:1\}$ (total non-$\infty$ pole order $\le 120 < 145$ including the RHS below). Exact integer verification (`checks/verify_proof_complete.py`, step [6]) establishes the exact identities:
$$4 b L_0 \Psi = (2a^2 + 39a^3 + 169a^4) + b(-2 - 24a - 156a^2 - 338a^3) + y(1 + 3a + 26a^2)$$
(verified through $q^{144}$), and hence via $x = 1 + 4a + 4b + 13ab - y$ and $u = b/a$,
$$4 L_0 \Psi = (23a + 169a^2 + 338a^3) + b(11 + 208a + 1183a^2 + 2197a^3) - y(2 + 39a + 169a^2) + u.$$
Applying the exact certified base cases $\widetilde{T}(a^j)$, $\widetilde{T}(ba^j)$, $\widetilde{T}(ya^j)$, and $a S(a) T(u) = a S(a) T(ba^{-1})$ gives the **exact** element $S(a) \cdot 4 L_1 \Psi \in \mathcal{M}$ (cross-checked directly against the $q$-expansion of $S(a) \cdot 4 L_1 \Psi$ through $q^{144}$, strictly exceeding the total pole bound $120$, and additionally cross-checked directly against the raw $\eta$-product $F(q)$ for $L_1[1..36]$). Direct inspection confirms:
1. Every coefficient $\tilde c_h$ of $S(a) \cdot 4 L_1 \Psi$ satisfies $v_{13}(\tilde c_h) \ge \pi(d(h)) + 1$, so $S(a) \cdot 4 L_1 \Psi \in 13\mathcal{L}$, and
2. $(S(a) \cdot 4 L_1 \Psi)(P_1) = (S(a) \cdot 4 L_1 \Psi)(P_2) = 0$ in $\mathbb{Q}(\alpha_0)$, so $S(a) \cdot 4 L_1 \Psi \in 13\mathcal{S}$.

By Proposition 1, $f_1 := 4 L_1 \Psi = S(a)^{-1}\bigl(S(a)\cdot 4 L_1 \Psi\bigr) \in 13\mathcal{S}$.

*(Equivalently, $\frac{f_1}{13} \in \mathcal{S}$, and modulo $13$, $\frac{S(a)\cdot 4 L_1 \Psi}{13} \equiv 2a + 3a^2 + 8b + 11ba + 7ya \pmod{13}$.)*

**Induction on $k \ge 1$:**
Define $f_k := 4 L_k \Psi$ for all $k \ge 1$. Since $L_{k+1} = U_{13}(L_k)$, we have $f_{k+1} = \Psi U_{13}(f_k / \Psi) = T(f_k)$ as formal $q$-series in $\mathbb{Z}[\![q]\!]$ for all $k \ge 1$. By the base case, $f_1 \in 13\mathcal{S}$. If $f_k \in 13^k \mathcal{S}$, then Proposition 2 gives (via the formal $q$-series identity $T = S(a)^{-1}\cdot\widetilde{T}$ in $\mathbb{Z}_{13}[\![q]\!]$)
$$f_{k+1} = T(f_k) = S(a)^{-1}\widetilde{T}(f_k) \in 13^{k+1} \mathcal{S}.$$
Thus for every $k \ge 1$,
$$4 L_k(\tau) \Psi(\tau) = f_k(\tau) \in 13^k \mathcal{S} \subset 13^k \mathcal{L} \subset 13^k \mathbb{Z}_{13}[\![q]\!].$$
Since $4$ and $\Psi(\tau) \in 1 + q\mathbb{Z}[\![q]\!]$ are both units in $\mathbb{Z}_{13}[\![q]\!]$, and $L_k(\tau) \in \mathbb{Z}[\![q]\!]$, it follows that
$$L_k(\tau) \in 13^k \mathbb{Z}[\![q]\!] \qquad \text{for all } k \ge 1.$$
Extracting the coefficient of $q^{n+1}$ yields
$$\overline{P}_{13,2}\bigl(4 \cdot 13^k (n + 1) - 1\bigr) \equiv 0 \pmod{13^k} \qquad \text{for all } k \ge 1 \text{ and } n \ge 0. \qquad \blacksquare$$
