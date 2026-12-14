module

public import Statement216
public import Runs

@[expose] public section
open PowerSeries

/-- Merta's full Conjecture 2.16, for every prime. -/
theorem merta_conjecture_2_16 : MertaStatement216 := by
  intro p hprime
  let : Fact p.Prime := ⟨hprime⟩
  have hT : (PowerSeries.mk fun m =>
      (((Nat.digits p m).sum % p : ℕ) : ZMod p)) = Merta.T p := by
    apply PowerSeries.ext
    intro m
    rw [coeff_mk, Merta.T, coeff_mk, Merta.digit, ZMod.natCast_mod]
  dsimp only
  rw [hT]
  constructor
  · refine ⟨Merta.inverse p, ⟨Merta.inverse_zero p, Merta.right_inverse p,
      Merta.left_inverse p⟩, ?_⟩
    intro C hC
    exact Merta.inverse_unique p C hC.1 hC.2.1
  · intro C hC
    rw [Merta.inverse_unique p C hC.1 hC.2.1]
    refine ⟨Merta216.density_zero p, Merta216.long_zeros p, ?_⟩
    intro v hv
    obtain ⟨M, ha, hb, hc⟩ := Merta216.maximum p v hv
    refine ⟨M, ha, hb, ?_⟩
    intro h3
    rw [Merta216.limit, ite_eq_left h3] at hc
    omega
