# Verification

This record separates the **exact-$\mathbb{Z}$ computer-assisted verification**, the **independent blind checks**, the **adversarial review**, and the **conditional Lean 4 formalization**. It does not claim external peer review or unconditional Lean formalization of classical modular-forms theory.

## 1. Exact-$\mathbb{Z}$ Python verifier

- **File:** `checks/verify_proof_complete.py` (Python 3 standard library only; tested with Python 3.14.7)
- **Working directory:** `solutions/alanazi-saikia-overpartition-conjecture-7-1`
- **Command:** `python3 -B checks/verify_proof_complete.py`
- **Observed result:** Exit code `0` (`41.15s`), zero modular heuristics:
  - `[1]` Ligozat cusp orders for $F$ on $\Gamma_0(104)$ and $a, b, y$ on $\Gamma_0(26)$ / $\Gamma_0(13)$: PASS.
  - `[2]` Exact $\mathbb{Q}(i)$ checks of $\gamma_1 = (17,-5;-78,23)$, $\gamma_2 = (-7,4;26,-15)$, eigenvalues $\chi_{13}(d)(c\tau_j+d)^2 = -\alpha_0^2$, elliptic stabilizers ($z_1, w_2, \rho_1, \rho_2$), $M_z(w_2)=z_1$, and $W_2$–$U_{13}$ commutation across all 13 cosets ($\chi_{13}(d)=+1$): PASS.
  - `[3]` Exact $\mathbb{Z}$ identities $E_2^{\chi_{13},1} = a E_2^{1,\chi_{13}}$ and $E_{2,13}^2 = (E_2^{1,\chi_{13}})^2 + 6 E_2^{1,\chi_{13}} E_2^{\chi_{13},1} + 13(E_2^{\chi_{13},1})^2$ (Sturm bounds $< 3$, $< 5$), numerical check of $E_2^{1,\chi_{13}}|_2 W_{13} = -\sqrt{13}\,E_2^{\chi_{13},1}$, and $M(a,b) = 0$ (valence bound $18 < 145$, checked through $q^{144}$): PASS.
  - `[4]` Exact $X_0(13)$ modular equation $P_2(a, X) = 0$ via Newton’s identities ($p_k = 13 U_{13}(a^{-k})$, $1 \le k \le 13$), plus exact $\mathbb{Q}(i)$ checks $P_2(\alpha_0, \alpha_0) = 0$, $P_2(\alpha_0, \overline{\alpha_0}) \ne 0$, $\partial_X P_2(\alpha_0, \alpha_0) \ne 0$, $da/dX = 169\alpha_0^4$: PASS.
  - `[5]` Exact denominator identity $N(a) = 13^{13}(1+6a+13a^2)S(a)^4$ and squarefreeness of $S(a)$ over $\mathbb{Q}$: PASS.
  - `[5b]` Explicit check that bare $T(1) = 1 + 784q + 417204q^2 + 223467472q^3 + \cdots$ disagrees with $1 + 784\,a(q) = 1 + 784q + 1568q^2 + \cdots$ at $q^2$, confirming that bare $T$ can have poles on $\mathbb{H}$ while the pole-cleared operator $\widetilde{T} = S(a)T$ is weakly holomorphic: PASS.
  - `[6]` Exact $\mathbb{Z}$ verification of $4bL_0\Psi$ (pole bound $13 < 145$), $4L_0\Psi$, and `Sf1 = S(a)*4*L_1*Psi` (pole bound $120 < 145$, checked through $q^{144}$, and additionally cross-checked directly against the raw $\eta$-product $F(q)$ for $L_1[1..36]$), `bad_f1 = 0`, and `Sf1(P_1) = Sf1(P_2) = 0` in $\mathbb{Q}(i)$: PASS.
  - `[7]` All 39 base cases of Lemma 2 certified over exact $\mathbb{Z}$ (`max_ST1 = 19`, `max_STb = 60`, `max_STy = 64`, all $< M_{\mathrm{check}} = 145$; `ST1[j][0] = 0`; `bad_all = 0`): PASS.

Note: a numerical sanity check in `[2]` checks $\min_{j \ne j_0} |1+6a+13a^2| \approx 0.246$, and `[3]` checks the $W_{13}$ scalar numerically; the algebraic proofs themselves use exact $\mathbb{Q}(i)$ / $\mathbb{Z}$ arithmetic and Miyake Theorem 7.2.12.

## 2. Independent blind arithmetic check & adversarial review

- **Adversarial review:** Audited `PROOF.md` and `checks/verify_proof_complete.py` line by line. Returned `PASS WITH MINOR FIXES` (2 fixable items: Step 1 $U_{13}$ conjugation order and explicit $U_2$ cusp-order derivation for $L_0 = U_4 F$; plus 9 minor sign/citation/terminology/docstring items). All 11 items were applied and re-verified.
- **Blind from-scratch reproduction (without running `verify_proof_complete.py`):**
  - Expanded $f_2^2 f_{13}^2 f_{52}/(f_1^2 f_4 f_{26}^2) \bmod 13^2$ up to $q^{2028}$: confirmed $\overline{P}_{13,2}(4\cdot 13(n+1)-1) \equiv 0 \pmod{13}$ for $n=0..14$ and $\overline{P}_{13,2}(4\cdot 169(n+1)-1) \equiv 0 \pmod{169}$ for $n=0..2$.
  - Negative controls: shifted indices $4\cdot 13(n+1)$ ($n=0..5$) give `[3, 4, 10, 7, 11, 10]` mod $13$; $k=0$ indices $4(n+1)-1$ ($n=0..5$) give `[6, 12, 3, 6, 11, 11]` mod $13$; off-orbit point $(1,1,1)$ evaluates $2a+3a^2+8b+11ba+7ya$ to $5 \not\equiv 0 \pmod{13}$.
  - Hand/arithmetic checks: Newman sums, determinants of $\gamma_1, \gamma_2, W_2^2$, $\det\bigl(\begin{smallmatrix}2&2\\2&3\end{smallmatrix}\bigr) = 2$, $M(2,3) \equiv 0 \pmod{13}$, $\pi(d_0+13)-\pi(d_0+1)=6$, and $r+\pi(d)-\pi(d+r) \ge \lfloor r/2\rfloor$.

## 3. Lean 4 + Mathlib formalization (conditional)

- **Toolchain:** `leanprover/lean4:v4.38.0-rc2` with Mathlib pinned in `lean/lake-manifest.json`
- **Working directory:** `solutions/alanazi-saikia-overpartition-conjecture-7-1/lean`
- **Commands:**
  ```sh
  lake exe cache get
  lake build
  lake env lean --stdin << 'EOF'
  import P132.Main
  #print axioms P132.conjecture_7_1
  #print axioms P132.CertCheck.all_39_base_cases_ok
  #print axioms P132.CertCheck.sf1_in_13L_ok
  #print axioms P132.CertCheck.sf1_vanish_P1_ok
  #print axioms P132.CertCheck.sf1_vanish_P2_ok
  EOF
  ```
- **Observed result:** `Build completed successfully (18499 jobs)`. All five declarations depend **only** on the three standard Lean axioms:
  ```text
  [propext, Classical.choice, Quot.sound]
  ```
  Zero `sorry`, zero `native_decide`, zero custom axioms.
- **What is formally proved by Lean’s kernel:**
  - `P132/Staircase.lean`: `BasisIdx`, `deg`, `qOrd`, `piFn`, `delta`, Proposition 1 bound, all 3 cases of the Lemma 2 Part 2 recurrence induction (including $k=1, h'\in\{a,b\}$), and `prop2_det_unit`.
  - `P132/Algebra.lean`: `afkPoly`, `SPoly`, `RPoly`, exact `ℚ(i)` checks for `γ₁`, `γ₂`, `W₂²` and eigenvalues $-\alpha_0^2$, algebraic factorization `M(α₀, b) = (b - α₀)(b - β₀)²`, Hensel root `aStar ∈ ℤ_[13]`, `bDbl`, `yDbl`, `isUnit_S_aStar`, and `R3` evaluations.
  - `P132/Banach.lean`: 13-adic Banach lattice `LatticeElem`, `toPS` (finite sum per coefficient), continuous `evP1, evP2` and `inS`, Proposition 1 (`mulSInv`, `mulR_iter_dvd`, `mulSInv_sub_mulR`), Proposition 2 (`dvd_13_all_of_inS_and_tail`), and `div13`.
  - `P132/CertData.lean` & `P132/CertCheck.lean`: pure kernel `decide` verification of all 9,629 exact integer terms (`all_39_base_cases_ok`), `sf1_in_13L_ok`, `sf1_vanish_P1_ok`, `sf1_vanish_P2_ok`, and `S_coeffs_ok`.
  - `P132/Main.lean`: `prop2_T_maps_S_to_13S` and the conditional main theorem `conjecture_7_1`.
- **Limitations / unformalized hypotheses:** `P132.conjecture_7_1` takes `h : ClassicalModularFacts`, explicitly bundling the classical modular-form inputs not yet available in Mathlib: modularity and cusp orders of $F, L_0, L_k, a, b, y, \Psi$; Miyake Theorem 7.2.12 ($E_2^{1,\chi_{13}}|_2 W_{13} = -\sqrt{13}\,E_2^{\chi_{13},1}$); valence/Sturm bridge on $X_0(13)$ and $X_0(26)$; analytic $\Psi$ divisor / Lemma 1 L’Hôpital limit; and the $q$-series bridge linking `CertData` to `L_0, a, b, y, Ψ`. The Lean proof also leaves minor unused-`simp`-arg linter warnings.

## 4. Prior-art searches

Checked on 2026-12-20 across arXiv (directly verifying [arXiv:2612.27900](https://arxiv.org/abs/2612.27900) has only version `[v1]`), DataCite, Zenodo, and GitHub (confirming [lefttosolve2/open-math-agents#315624](https://github.com/lefttosolve2/open-math-agents/pull/315624) is an open problem proposal only). No prior proof covering general $k \ge 1, n \ge 0$ was found. A failed search is not proof of novelty.
