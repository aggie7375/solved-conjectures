module

public import Statement
public import Merta

/-! Bridge from the proof's canonical inverse to the source-side specification. -/

@[expose] public section
open PowerSeries

/-- Literal endpoint, explicit modular reduction, two-sided existence and uniqueness,
and vanishing for every inverse. No free parameters or hypotheses. -/
theorem merta_conjecture_2_15 : MertaStatement := by
  intro p hprime h3
  let : Fact p.Prime := ⟨hprime⟩
  have hF : (PowerSeries.mk fun n =>
      (((Nat.digits p n).sum % p : ℕ) : ZMod p)) = Merta.T p := by
    apply PowerSeries.ext
    intro n
    rw [coeff_mk, Merta.T, coeff_mk, Merta.digit, ZMod.natCast_mod]
  have hi : (p + (p - 4)) / 2 = p - 2 := by omega
  dsimp only
  rw [hF, hi]
  constructor
  · refine ⟨Merta.inverse p, ⟨Merta.inverse_zero p, Merta.right_inverse p,
      Merta.left_inverse p⟩, ?_⟩
    intro Q hQ
    exact Merta.inverse_unique p Q hQ.1 hQ.2.1
  · intro Q hQ n i lo upper
    rw [Merta.inverse_unique p Q hQ.1 hQ.2.1]
    exact Merta.conjecture_2_15 p h3 n i lo upper
