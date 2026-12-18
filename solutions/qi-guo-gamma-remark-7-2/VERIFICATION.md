[Statement](README.md) · [Written proof](PROOF.md) · [Lean source](lean/Main.lean)

# Verification

## Statement comparison

Codex compared the formal statement with [Remark 7(2), equation (4.14)](https://arxiv.org/pdf/1001.1495v2#page=7) and [§5.2(2), equation (5.4)](https://publi.math.unideb.hu/paper/1662/download/10_5486_PMD_2012_5010.pdf#page=8) on 17 December 2026.

- `QiGuo.f` uses Mathlib's real gamma function at $x$, natural logarithms and the specified value $-(1+\tau)\gamma$ at $x=1$. The domain restriction appears in the theorem.
- `QiGuo.reversal` proves $f_\tau(9)<f_\tau(8)$ for every real $\tau\ge2547$. The proof uses the strict logarithmic tangent inequality on a ratio and its reciprocal to obtain the bounds in the written proof.
- `QiGuo.counterexample` specializes to $\tau=3000$. The theorem `QiGuo.disproof` negates the assertion that every positive real parameter gives a strictly increasing function on the positive reals. It supplies the domain and order proofs for 8 and 9.

## Reproduce the checks

Start in this solution directory with Lean 4.35.0 and Lake on the path. The [manifest](lean/lake-manifest.json) pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Lake can fetch dependencies on a fresh checkout. The cache command retrieves compiled dependencies.

```sh
cd lean
lean --version
lake exe cache get Mathlib.Analysis.SpecialFunctions.Gamma.Basic Mathlib.NumberTheory.Harmonic.EulerMascheroni Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith
lake build Main
lake env lean -DwarningAsError=true Main.lean
lake env leanchecker Main
```

The build, warning-as-error check and kernel replay of `Main` all succeeded with Lean 4.35.0. Each of the three theorem audits printed only `propext`, `Classical.choice` and `Quot.sound`. No proof placeholders or additional axioms were used.

## Scope of review

Two automated Math Harness checks accepted the mathematical argument. A separate literature review found no earlier resolution in the sources examined. The Lean check establishes the encoded theorems. The source comparison and literature search remain subject to human review, and the search cannot establish priority.
