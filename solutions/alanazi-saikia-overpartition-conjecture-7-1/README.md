[← All solutions](../../README.md) · [Proof](PROOF.md) · [Checks](VERIFICATION.md) · [Lean](lean/P132/Main.lean)

# Alanazi and Saikia’s Conjecture 7.1 on restricted overpartitions

**Proved · Number theory · Exact-ℤ verification & conditional Lean 4 formalization**

## Original question

Abdulaziz M. Alanazi and Manjil P. Saikia introduced two-parameter restricted overpartitions in [arXiv:2612.27900v1](https://arxiv.org/abs/2612.27900v1), *Two-Parameter Restricted Overpartitions and their Arithmetic Properties* (submitted 2026-12-17). In Section 7, Conjecture 7.1, they ask:

Let $f_m := \prod_{j \ge 1}(1 - q^{mj})$ and define $\overline{P}_{13,2}(n)$ by

$$\sum_{n \ge 0} \overline{P}_{13,2}(n) q^n = \frac{f_2^2 f_{13}^2 f_{52}}{f_1^2 f_4 f_{26}^2}.$$

Then for all integers $k \ge 1$ and all integers $n \ge 0$,

$$\overline{P}_{13,2}\bigl(4 \cdot 13^k (n + 1) - 1\bigr) \equiv 0 \pmod{13^k}.$$

## Resolution

The conjecture holds for all $k \ge 1$ and all $n \ge 0$.

**Proof idea.** Applying Atkin’s $U_4 = U_2^2$ operator to $F(\tau) = q\sum_{n\ge 0}\overline{P}_{13,2}(n)q^n \in M_0^!(\Gamma_0(104), \chi_{13})$ produces $L_0 = U_4 F \in M_0^!(\Gamma_0(26), \chi_{13})$, and $L_k := U_{13}^k L_0$ preserves this space. Using the Hauptmodul $a(\tau) = (\eta(13\tau)/\eta(\tau))^2$, $b(\tau) = a(2\tau)$, and $y(\tau) = b(\tau)^2/a(\tau)$, the weight-$2$ Eisenstein ratio $\Psi(\tau) := E_{2,13}(\tau)/E_2^{1,\chi_{13}}(\tau) \in 1 + q\mathbb{Z}[\![q]\!]$ satisfies $\Psi^2 = 1 + 6a + 13a^2$, is holomorphic on $\mathbb{H}$, and vanishes only simply at the $\Gamma_0(13)$-orbits of $z_1 = (-5+i)/26$ and $z_2 = (5+i)/26$ (giving points $P_1 = (\alpha_0, \alpha_0)$ and $P_2 = (\alpha_0, \beta_0)$ on $X_0(26)$).

The induced operator $T(f) := \Psi\,U_{13}(f/\Psi)$ acquires a single denominator polynomial $S(a) \in 1 + 13a\mathbb{Z}[13a]$ (from $N(a) = 13^{13}(1+6a+13a^2)S(a)^4$). On the $13$-adic Banach completion $\mathcal{L}$ of the weighted basis $\{13^{\lfloor(d(g)-1)/2\rfloor} g : g \in \mathcal{B}\}$ of the ideal $\mathcal{M} \subset \mathbb{Z}[a]\oplus b\mathbb{Z}[a]\oplus y\mathbb{Z}[a]$, the codimension-$2$ sublattice $\mathcal{S} = \{f \in \mathcal{L} : f(P_1) = f(P_2) = 0\}$ satisfies:

1. **Lemma 1 (Eigenfunctionals):** $(Tf)(z_1) = -\alpha_0^2 f(z_1)$ and $(Tf)(w_2) = -\alpha_0^2 f(w_2)$ via explicit $\Gamma_0(26)$ matrices $\gamma_1, \gamma_2$ and L’Hôpital’s rule.
2. **Lemma 2 (Exact $13$-adic staircase):** $\widetilde{T} := S(a)T$ satisfies $\pi(d(g)) + v_{13}(\tilde c_{g,h}) \ge \pi(d(h)) + \delta(h)$ (certified exactly over $\mathbb{Z}$ for $39$ base cases, then extended to all $g \in \mathcal{B}$ by induction via the exact $X_0(13)$ modular equation $P_2(a, X) = 0$).
3. **Propositions 1–2:** $S(a)^{-1}$ acts continuously on $\mathcal{L}$ and preserves $\mathcal{S}$, while $\det\begin{pmatrix}2&2\\2&3\end{pmatrix} = 2 \not\equiv 0 \pmod{13}$ forces $\widetilde{T}(\mathcal{S}) \subseteq 13\mathcal{S}$ and hence $T(\mathcal{S}) \subseteq 13\mathcal{S}$ in $\mathbb{Z}_{13}[\![q]\!]$.

Exact verification certifies the base case $f_1 := 4L_1\Psi \in 13\mathcal{S}$ (with $(S(a)\cdot 4L_1\Psi)/13 \equiv 2a + 3a^2 + 8b + 11ba + 7ya \pmod{13}$, showing sharpness at $k=1$). Induction gives $f_k = 4L_k\Psi = T^{k-1}(f_1) \in 13^k\mathcal{S} \subset 13^k\mathbb{Z}_{13}[\![q]\!]$; since $4$ and $\Psi$ are units in $\mathbb{Z}_{13}[\![q]\!]$, $L_k \in 13^k\mathbb{Z}[\![q]\!]$ for all $k \ge 1$.

See the [complete proof](PROOF.md), the [verification record](VERIFICATION.md), and the [conditional Lean 4 formalization](lean/P132/Main.lean).

## Attribution and prior work

- **Original conjecture:** Abdulaziz M. Alanazi and Manjil P. Saikia, [arXiv:2612.27900v1](https://arxiv.org/abs/2612.27900v1) (submitted 2026-12-17), Section 7, Conjecture 7.1. Only `[v1]` existed on arXiv as of 2026-12-20; the paper proves specific congruences (and notes finite cases such as $k=2$ fall to Radu–Sellers), leaving general $k \ge 1$ open.
- **Related public record:** [lefttosolve2/open-math-agents PR #315624](https://github.com/lefttosolve2/open-math-agents/pull/315624) (2026-12-18) lists Conjecture 7.1 as an open problem proposal, not a solution.
- **Prior-art checks (2026-12-20):** Targeted searches across arXiv, DataCite, Zenodo, and GitHub found no prior proof or counterexample covering general $k \ge 1$ and $n \ge 0$. A failed search is not proof of novelty.
- **Solution & formalization:** Produced by Gemini 4 Helium using an exact-$\mathbb{Z}$ Python verifier (`checks/verify_proof_complete.py`), an adversarial review pass, a blind arithmetic reproduction, and a **conditional** Lean `v4.38.0-rc2` + Mathlib formalization (`lean/`). (Revision 2026-12-20: corrected Step 5 of `PROOF.md` to distinguish bare $T$, which can have poles on $\mathbb{H}$, from the pole-cleared weakly holomorphic operator $\widetilde{T} = S(a)T$, and moved the weak-holomorphicity statement to Step 6.) This entry has not undergone external peer review.
