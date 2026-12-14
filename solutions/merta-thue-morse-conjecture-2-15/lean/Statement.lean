module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Source-side specification

Merta, arXiv:1810.03533v3, §§1, 2.1, 2.4, Conjecture 2.15.
This module does not import the proof. It uses the printed upper endpoint
and an explicit reduction of the digit sum modulo p.

In Mathlib, PowerSeries.subst Q F means F(Q(X)).
-/

@[expose] public section
open PowerSeries

/-- The inverse must exist uniquely, and every such series must have
zero coefficients for the indicated exponents. -/
def MertaStatement : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p →
    let F : PowerSeries (ZMod p) := PowerSeries.mk fun n =>
      (((Nat.digits p n).sum % p : ℕ) : ZMod p)
    let isInverse : PowerSeries (ZMod p) → Prop := fun Q =>
      constantCoeff Q = 0 ∧ PowerSeries.subst Q F = X ∧ PowerSeries.subst F Q = X
    (∃! Q, isInverse Q) ∧
    ∀ Q, isInverse Q → ∀ n i : ℕ,
      (p + 1) / 2 ≤ i → i ≤ (p + (p - 4)) / 2 → coeff (p * n + i) Q = 0
