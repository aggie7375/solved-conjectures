module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Vanishing coefficients of the inverse generalized Thue–Morse series

Łukasz Merta, DMTCS 22(1), article 15, Conjecture 2.15.
The proof completes a square in formal power series over the prime field.
-/

@[expose] public section
noncomputable section
open PowerSeries

namespace Merta

variable (p : ℕ) [hp : Fact p.Prime]

/-- Base-p digit sum reduced in the prime field. -/
def digit (n : ℕ) : ZMod p := ((Nat.digits p n).sum : ZMod p)

/-- The ordinary generating series of the generalized Thue–Morse sequence. -/
def T : PowerSeries (ZMod p) := PowerSeries.mk (digit p)

theorem T_zero : constantCoeff (T p) = 0 := by
  simp [T, digit]

theorem T_linear : coeff 1 (T p) = 1 := by
  simp [T, digit, Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt]

theorem T_unit : IsUnit (coeff 1 (T p)) := by
  rw [T_linear]
  exact isUnit_one

/-- Compositional inverse, constructed by Mathlib's coefficient recursion. -/
def inverse : PowerSeries (ZMod p) := (T p).substInvOfIsUnit (T_unit p)

/-- The sequence called c^(p) in the source. -/
def c (m : ℕ) := coeff m (inverse p)

theorem inverse_zero : constantCoeff (inverse p) = 0 :=
  constantCoeff_substInvOfIsUnit (T p) (T_unit p)

theorem right_inverse : PowerSeries.subst (inverse p) (T p) = X :=
  subst_substInvOfIsUnit_right (T p) (T_zero p) (T_unit p)

theorem left_inverse : PowerSeries.subst (T p) (inverse p) = X :=
  subst_substInvOfIsUnit_left (T p) (T_zero p) (T_unit p)

theorem inverse_unique (Q : PowerSeries (ZMod p)) (hQ : constantCoeff Q = 0)
    (h : PowerSeries.subst Q (T p) = X) : Q = inverse p :=
  eq_substInvOfIsUnit_of_subst_eq_X (T p) (T_zero p) (T_unit p)
    (HasSubst.of_constantCoeff_zero' hQ) h

/-- Splitting off the least significant digit. In ZMod p, n % p and n agree. -/
theorem digit_step (n : ℕ) : digit p n = n + digit p (n / p) := by
  by_cases hn : n = 0
  · simp [hn]
  unfold digit
  rw [Nat.digits_def' hp.out.one_lt (Nat.pos_of_ne_zero hn), List.sum_cons,
    Nat.cast_add, ZMod.natCast_mod]

/-- Frobenius inserts p - 1 zero coefficients after each coefficient. -/
theorem coeff_frobenius (F : PowerSeries (ZMod p)) (n : ℕ) :
    coeff n (F ^ p) = if p ∣ n then coeff (n / p) F else 0 := by
  rw [← PowerSeries.map_frobenius_expand p hp.out.ne_zero, coeff_map,
    frobenius_def, ZMod.pow_card, coeff_expand]

def Y : PowerSeries (ZMod p) := (1 - X) * T p

theorem Y_succ (n : ℕ) : coeff (n+1) (Y p) = digit p (n+1) - digit p n := by
  rw [Y, sub_mul, one_mul, map_sub, coeff_succ_X_mul, T, coeff_mk, coeff_mk]

theorem difference_zero : constantCoeff (Y p - Y p ^ p) = 0 := by
  simp [Y, T_zero, hp.out.ne_zero]

/-- Consecutive digit sums differ by one unless a carry propagates.
The carry contributes exactly the Frobenius term. -/
theorem difference_succ (n : ℕ) : coeff (n+1) (Y p - Y p ^ p) = 1 := by
  rw [map_sub, Y_succ, coeff_frobenius, digit_step p (n+1), digit_step p n,
    Nat.cast_add, Nat.cast_one]
  split_ifs with h
  · rw [Nat.succ_div_of_dvd h, Y_succ]
    ring
  · rw [Nat.succ_div_of_not_dvd h]
    ring

theorem digit_equation : (1 - X) * (Y p - Y p ^ p) = X := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [difference_zero]
  | succ n =>
    rw [coeff_succ_X_mul, difference_succ, coeff_X]
    cases n with
    | zero => simp [difference_zero]
    | succ n => simp [difference_succ]

/-- Merta's auxiliary series S_p. -/
def U : PowerSeries (ZMod p) := X * (1 - inverse p)

theorem quadratic : U p ^ 2 + (1 - U p ^ p) * U p = X := by
  have hs := HasSubst.of_constantCoeff_zero' (inverse_zero p)
  let e : PowerSeries (ZMod p) →ₐ[ZMod p] PowerSeries (ZMod p) :=
    PowerSeries.substAlgHom hs
  have ex : e X = inverse p := substAlgHom_X hs
  have et : e (T p) = X := by
    unfold e
    rw [coe_substAlgHom]
    exact right_inverse p
  have ey : e (Y p) = U p := by
    rw [Y, map_mul, map_sub, map_one, ex, et, U, mul_comm]
  have h := congrArg e (digit_equation p)
  rw [map_mul, map_sub, map_one, ex, map_sub, map_pow, ey] at h
  unfold U at *
  linear_combination (X : PowerSeries (ZMod p)) * h

/-- Frobenius powers have no nonzero residue classes in their support. -/
theorem coeff_sparse (F : PowerSeries (ZMod p)) (n r : ℕ)
    (hr : 0 < r) (hlt : r < p) : coeff (p*n+r) (F^p) = 0 := by
  rw [coeff_frobenius, ite_eq_right]
  rw [Nat.dvd_add_right (Nat.dvd_mul_right p n)]
  exact Nat.not_dvd_of_pos_of_lt hr hlt

/-- Each new linear factor can raise the residue by at most one.
The induction absorbs all sparse factors into the arbitrary p-th power F^p. -/
theorem support_bound (W : PowerSeries (ZMod p)) (n d : ℕ) :
    ∀ (F : PowerSeries (ZMod p)) (r : ℕ), d < r → r < p →
      coeff (p*n+r) ((W^p + 4*X)^d * F^p) = 0 := by
  induction d with
  | zero =>
    intro F r hr hlt
    rw [pow_zero, one_mul]
    exact coeff_sparse p F n r hr hlt
  | succ d ih =>
    intro F r hr hlt
    cases r with
    | zero => omega
    | succ r =>
      have h :
          (W^p + 4*X)^(d+1) * F^p =
            (W^p + 4*X)^d * (W*F)^p +
            4 • (((W^p + 4*X)^d * F^p) * X) := by
        rw [pow_succ, mul_pow, nsmul_eq_mul]
        norm_num
        ring
      rw [h, map_add, map_nsmul, ih (W*F) (r+1) (by omega) hlt,
        ← Nat.add_assoc, coeff_succ_mul_X, ih F r (by omega) (by omega)]
      simp

def V : PowerSeries (ZMod p) := 2 * U p + (1 - U p ^ p)

theorem V_zero : constantCoeff (V p) = 1 := by
  simp [V, U, hp.out.ne_zero]

theorem square_identity :
    V p ^ 2 = ((1 - U p)^2)^p + 4*X := by
  have hs : (1 - U p)^p = 1 - U p ^ p := by
    rw [← PowerSeries.map_frobenius_expand p hp.out.ne_zero (f := 1 - U p),
      map_sub, map_sub, map_one, map_one, PowerSeries.map_frobenius_expand]
  rw [pow_right_comm (1 - U p) 2 p, hs, V]
  linear_combination 4 * quadratic p

/-- Express the chosen square root using only a finite power and a sparse unit. -/
theorem square_factor (h3 : 3 < p) :
    V p = (((1 - U p)^2)^p + 4*X)^((p+1)/2) * ((V p)⁻¹)^p := by
  have he : 2 * ((p+1)/2) = p+1 := by
    obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two (by omega)
    omega
  have hv : V p * (V p)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [V_zero]; exact one_ne_zero)
  rw [← square_identity, ← pow_mul, he, pow_succ', mul_assoc, ← mul_pow,
    hv, one_pow, mul_one]

theorem U_vanish (h3 : 3 < p) (n r : ℕ) (hlo : (p+1)/2 < r) (hhi : r < p) :
    coeff (p*n+r) (U p) = 0 := by
  have h : coeff (p*n+r) (V p) = 0 := by
    rw [square_factor p h3]
    exact support_bound p _ n _ _ r hlo hhi
  have hpos : 0 < r := by omega
  have hn : p*n+r ≠ 0 := by omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    have ht : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp ht
  rw [V, two_mul, map_add, map_add, map_sub, coeff_one, ite_eq_right hn,
    coeff_sparse p (U p) n r hpos hhi, sub_zero, add_zero, ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left htwo

/-- The shift U = X - X C moves coefficient m of C to degree m+1 of U. -/
theorem U_shift (m : ℕ) (hm : 0 < m) : coeff (m+1) (U p) = -c p m := by
  rw [U, coeff_succ_X_mul, map_sub, coeff_one, ite_eq_right (by omega), zero_sub, c]

/-- Conjecture 2.15, including both endpoints and n = 0. -/
theorem conjecture_2_15 (h3 : 3 < p) (n i : ℕ)
    (lo : (p+1)/2 ≤ i) (hi : i ≤ p-2) : c p (p*n+i) = 0 := by
  have h := U_vanish p h3 n (i+1) (by omega) (by omega)
  rw [← Nat.add_assoc, U_shift p _ (by omega), neg_eq_zero] at h
  exact h

end Merta
