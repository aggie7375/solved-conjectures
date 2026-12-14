module

public import Residue

@[expose] public section
noncomputable section
open PowerSeries

namespace Merta216

variable (p : ℕ) [hp : Fact p.Prime]

/-- Coefficientwise degree bound for a polynomial viewed as a series. -/
def Bounded {R : Type} [CommRing R] (H : PowerSeries R) (b : ℕ) : Prop :=
  ∀ i : ℕ, b < i → coeff i H = 0

theorem Bounded.mul {R : Type} [CommRing R] {H K : PowerSeries R} {a b : ℕ}
    (h : Bounded H a) (k : Bounded K b) : Bounded (H*K) (a+b) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  change coeff i H * coeff j K = 0
  have e : i+j = n := Finset.mem_antidiagonal.mp hij
  by_cases hi : a < i
  · rw [h i hi, zero_mul]
  · rw [k j (by omega), mul_zero]

theorem Bounded.pow {R : Type} [CommRing R] {H : PowerSeries R} {a : ℕ}
    (h : Bounded H a) (d : ℕ) : Bounded (H^d) (a*d) := by
  induction d with
  | zero =>
    intro n hn
    rw [pow_zero, coeff_one, ite_eq_right (by omega)]
  | succ d ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul h

theorem A_bound : Bounded (A p) p := by
  intro n hn
  have := hp.out.one_lt
  rw [A, map_sub, map_add, coeff_X_pow, coeff_one, coeff_X,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

theorem D_bound : Bounded (X * D p) (1+p) := by
  apply Bounded.mul
  · intro n h
    rw [coeff_X, ite_eq_right (by omega)]
  · intro n h
    have := hp.out.one_lt
    rw [D, map_add, A_bound p n h, coeff_X, ite_eq_right (by omega), add_zero]

theorem power_sparse (G : PowerSeries (ZMod p)) (k j : ℕ)
    (h : coeff j (G^(p^k)) ≠ 0) : p^k ∣ j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, Merta.coeff_frobenius] at h
    split_ifs at h with hd
    · rw [pow_succ, mul_comm]
      obtain ⟨l,hl⟩ := ih (j / p) h
      exact ⟨l, by rw [mul_assoc, ← hl, Nat.mul_div_cancel' hd]⟩
    · contradiction

/-- If the low-degree factor cannot reach a residue modulo p^k, multiplying
by a p^k-th power cannot restore it. -/
theorem gap (H G : PowerSeries (ZMod p)) (k b m : ℕ)
    (hh : Bounded H b) (hg : b < m % (p^k)) :
    coeff m (H * G^(p^k)) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have he : i+j=m := Finset.mem_antidiagonal.mp hij
  change coeff i H * coeff j (G^(p^k)) = 0
  by_cases hz : coeff j (G^(p^k)) = 0
  · rw [hz, mul_zero]
  · obtain ⟨l,rfl⟩ := power_sparse p G k j hz
    rw [← he, Nat.add_mul_mod_self_left] at hg
    rw [hh i (lt_of_lt_of_le hg (Nat.mod_le _ _)), zero_mul]

/-- Negative exponent split. If m+1+d = (a+1)P, peel off A^d. -/
theorem factor (m d a P : ℕ) (he : m+1+d = (a+1)*P) :
    Q p ^ (m+1) = A p ^ d * (Q p ^ (a+1))^P := by
  rw [← pow_mul, ← he, pow_add _ (m+1) d, mul_left_comm, ← mul_pow, AQ, one_pow, mul_one]


theorem cube_large : p + 3 ≤ p^3 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have h : 4 ≤ p^2 := Nat.pow_le_pow_left hp2 2
  have h' := Nat.mul_le_mul_right p h
  rw [pow_succ]
  omega

/-- Three digits p-1 starting at position j, numbered from the units.
a holds the more significant digits and r the j less significant ones. -/
theorem forbidden (j a r : ℕ) (hr : r < p^j) :
    coeff (p^(j+3)*a + ((p^3-1)*p^j+r)) (Merta.U p) = 0 := by
  let m := p^(j+3)*a + ((p^3-1)*p^j+r)
  let d := p^j - (r+1)
  have hq := cube_large p
  have hP : p^(j+3) = (p^3-1)*p^j + p^j := by
    rw [pow_add, mul_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have he : m+1+d = (a+1)*p^(j+3) := by
    unfold m d
    rw [Nat.succ_mul, mul_comm a]
    omega
  have hdeg : 1+p+p*d < (p^3-1)*p^j := by
    have h1 : p*(d+1) ≤ p*p^j := Nat.mul_le_mul_left p (by unfold d; omega)
    have h2 := Nat.mul_le_mul_right (p^j) (show p+2 ≤ p^3-1 by omega)
    rw [Nat.mul_succ] at h1
    rw [Nat.add_mul] at h2
    omega
  change coeff m (Merta.U p) = 0
  rw [residue, factor p m d a _ he, ← mul_assoc]
  apply gap p _ _ _ _ _ ((D_bound p).mul ((A_bound p).pow d))
  unfold m
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

end Merta216
