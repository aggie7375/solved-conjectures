module

public import Merta
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section
noncomputable section
open PowerSeries
namespace Merta216

/- Integral cancellation for the constant term in a change of variables.
   Multiplication by n+1 is injective here, even when p divides n+1. -/
theorem cancel_integral (a : (PowerSeries ℤ)ˣ) (n : ℕ) :
    coeff (n+1) (((a : PowerSeries ℤ) + X * derivative (a : PowerSeries ℤ)) *
      (↑a⁻¹ : PowerSeries ℤ)^(n+2)) = 0 := by
  let q : PowerSeries ℤ := ↑a⁻¹
  have h : (a : PowerSeries ℤ) * q = 1 := a.mul_inv
  have hd : derivative (q^(n+1)) =
      -((↑(n+1 : ℕ) : PowerSeries ℤ) * (derivative (a : PowerSeries ℤ) * q^(n+2))) := by
    rw [derivative_pow, Nat.add_sub_cancel]
    have hq : derivative q = -q^2 * derivative (a : PowerSeries ℤ) := derivative_inv a
    rw [hq, pow_add q n 2]
    ring
  have e := congrArg (coeff n) hd
  rw [coeff_derivative, map_neg, coeff_natCast_mul, Nat.cast_add, Nat.cast_one] at e
  have hmul : (a : PowerSeries ℤ) * q^(n+2) = q^(n+1) := by
    rw [pow_succ' q (n+1), ← mul_assoc, h, one_mul]
  change coeff (n+1) (((a : PowerSeries ℤ) + X * derivative (a : PowerSeries ℤ)) * q^(n+2)) = 0
  rw [add_mul, hmul, mul_assoc X, map_add, coeff_succ_X_mul]
  apply mul_left_cancel₀ (show (↑n + 1 : ℤ) ≠ 0 by omega)
  rw [mul_zero]
  linear_combination e

variable (p : ℕ) [hp : Fact p.Prime]

def A : PowerSeries (ZMod p) := 1 + X - X^p
def D : PowerSeries (ZMod p) := A p + X
def Q : PowerSeries (ZMod p) := (A p)⁻¹

theorem A_zero : constantCoeff (A p) = 1 := by simp [A, hp.out.ne_zero]
theorem AQ : A p * Q p = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [A_zero]; exact one_ne_zero)

theorem cancel_mod (n : ℕ) : coeff (n+1) (D p * Q p^(n+2)) = 0 := by
  let b : PowerSeries ℤ := 1 + X - X^p
  have hb : IsUnit b := by
    rw [isUnit_iff_constantCoeff]
    simp [b, hp.out.ne_zero]
  let a := hb.unit
  let f := PowerSeries.map (Int.castRingHom (ZMod p))
  have fa : f (a : PowerSeries ℤ) = A p := by
    change f b = A p
    simp [f,b,A]
  have fq : f (↑a⁻¹ : PowerSeries ℤ) = Q p := by
    calc
      _ = (A p * Q p) * f (↑a⁻¹ : PowerSeries ℤ) := by rw [AQ, one_mul]
      _ = Q p * (f (a : PowerSeries ℤ) * f (↑a⁻¹ : PowerSeries ℤ)) := by rw [fa]; ring
      _ = _ := by rw [← map_mul, a.mul_inv, map_one, mul_one]
  have fd : f (derivative (a : PowerSeries ℤ)) = 1 := by
    change f (derivative b) = 1
    unfold b
    rw [map_sub, map_add, derivative_one, derivative_X, derivative_pow]
    simp [f]
    simpa only [map_natCast, map_zero] using congrArg (PowerSeries.C (R := ZMod p)) (ZMod.natCast_self p)
  have he := cancel_integral a n
  have he' := congrArg (Int.castRingHom (ZMod p)) he
  rw [← coeff_map, map_zero] at he'
  change coeff (n+1) (f _) = 0 at he'
  rw [map_mul f, map_add f, map_mul f, fa, fd, mul_one, map_pow f, fq, show f X = X from PowerSeries.map_X _] at he'
  exact he'


def F : PowerSeries (ZMod p) := X * A p

theorem F_zero : constantCoeff (F p) = 0 := by simp [F]

theorem UF : PowerSeries.subst (F p) (Merta.U p) = X := by
  have hlin : IsUnit (coeff 1 (F p)) := by
    rw [F, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply, A_zero]
    exact isUnit_one
  have hz : constantCoeff (Merta.U p) = 0 := by simp [Merta.U]
  have hs := HasSubst.of_constantCoeff_zero' hz
  apply subst_eq_X_of_subst_eq_X (F p) (F_zero p) hlin hs
  let e : PowerSeries (ZMod p) →ₐ[ZMod p] PowerSeries (ZMod p) :=
    PowerSeries.substAlgHom hs
  have ex : e X = Merta.U p := substAlgHom_X hs
  rw [← coe_substAlgHom hs]
  change e (F p) = X
  rw [F,A,map_mul,map_sub,map_add,map_one,map_pow,ex]
  linear_combination Merta.quadratic p

/-- Change variables in a coefficient. The positive-degree constant
contribution vanishes by integral cancellation, with no division mod p. -/
theorem change_variable (m : ℕ) (H : PowerSeries (ZMod p)) :
    coeff m (PowerSeries.subst (F p) H * (D p * Q p^(m+1))) = coeff m H := by
  have hs := HasSubst.of_constantCoeff_zero' (F_zero p)
  let e : PowerSeries (ZMod p) →ₐ[ZMod p] PowerSeries (ZMod p) :=
    PowerSeries.substAlgHom hs
  have ex : e X = F p := substAlgHom_X hs
  have ec (z : ZMod p) : e (C z) = C z := by
    unfold e
    rw [coe_substAlgHom]
    exact subst_C z
  rw [← coe_substAlgHom hs]
  change coeff m (e H * (D p * Q p^(m+1))) = coeff m H
  induction m generalizing H with
  | zero =>
    have eq : constantCoeff (Q p) = 1 := by
      simpa only [map_mul, A_zero, one_mul, map_one] using congrArg constantCoeff (AQ p)
    rw [eq_X_mul_shift_add_const H, map_add e, map_mul e, ex, ec]
    simp [F_zero, D, A_zero, eq]
  | succ m ih =>
    let G := PowerSeries.mk (fun n => coeff (n+1) H)
    have re : H = X * G + C (constantCoeff H) := eq_X_mul_shift_add_const H
    have he : F p * e G * (D p * Q p^(m+1+1)) =
        X * (e G * (D p * Q p^(m+1))) := by
      rw [F, pow_succ (Q p) (m+1)]
      linear_combination X * e G * D p * Q p^(m+1) * AQ p
    conv_lhs => rw [re]
    rw [map_add e, map_mul e, ex, ec, add_mul, he, map_add, coeff_succ_X_mul,
      coeff_C_mul, cancel_mod, mul_zero, add_zero, ih]
    exact coeff_mk _ _

theorem residue (m : ℕ) :
    coeff m (Merta.U p) = coeff m (X * D p * Q p^(m+1)) := by
  have h := change_variable p m (Merta.U p)
  rw [UF, ← mul_assoc] at h
  exact h.symm

end Merta216
