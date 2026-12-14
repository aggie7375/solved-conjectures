module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Łukasz Merta, §2.4, Conjecture 2.16 (arXiv:1810.03533v3, p. 12)

Source specification, independent of the proof modules. PowerSeries.subst Q T
means T(Q(X)). Frequency uses the initial segments [0,N) and a real limit.
-/

@[expose] public section
open PowerSeries Filter Topology Finset

/-- A word of length zero is permitted, as usual for a maximum of run lengths. -/
def MertaStatement216 : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    let T : PowerSeries (ZMod p) := PowerSeries.mk fun m =>
      (((Nat.digits p m).sum % p : ℕ) : ZMod p)
    let isInverse : PowerSeries (ZMod p) → Prop := fun C =>
      constantCoeff C = 0 ∧ PowerSeries.subst C T = X ∧ PowerSeries.subst T C = X
    (∃! C, isInverse C) ∧
    ∀ C, isInverse C →
      let c := fun n : ℕ => coeff n C
      Tendsto (fun N : ℕ => (((range N).filter fun n => c n = 0).card : ℝ) / N)
        atTop (𝓝 1) ∧
      (∀ L : ℕ, ∃ s : ℕ, ∀ j : ℕ, j < L → c (s+j) = 0) ∧
      (∀ v : ZMod p, v ≠ 0 →
        ∃ M : ℕ, (∃ s : ℕ, ∀ j : ℕ, j < M → c (s+j) = v) ∧
          (∀ s L : ℕ, (∀ j : ℕ, j < L → c (s+j) = v) → L ≤ M) ∧
          (3 < p → 2*M ≤ p+3))
