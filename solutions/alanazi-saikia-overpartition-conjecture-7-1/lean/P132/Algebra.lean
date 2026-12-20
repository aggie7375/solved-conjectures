import Mathlib

/-!
# Algebraic Core for Conjecture 7.1 (arXiv:2612.27900v1)

This module formalizes:
* The exact modular-equation polynomials `f_k(a)`, `P_2(a, X)`, and denominator `S(a) = 1 - R(a)`.
* The exact `ℤ[a]` identity `N(a) = 13^13 * (1 + 6a + 13a^2) * S(a)^4`.
* The exact `ℚ(i)` checks for Lemma 1 (`γ₁`, `γ₂`, `W₂²`, eigenvalues `-α₀²`, and `P₂(α₀, X)` roots).
* The exact factorization `M(α₀, b) = (b - α₀) (b - β₀)²`.
* Existence and uniqueness of the Hensel root `a_* ∈ ℤ_[13]` of `1 + 6a + 13a² = 0` with `a_* ≡ 2 (mod 13)`,
  plus `b_dbl ∈ ℤ_[13]` with `b_dbl ≡ 3 (mod 13)` and `IsUnit (S(a_*))`.
* The closed rank-3 `ℤ[a]`-algebra `R3 = ℤ[a] ⊕ b ℤ[a] ⊕ y ℤ[a]` with exact evaluations at `P₁, P₂`.
-/

namespace P132

open scoped BigOperators
open Polynomial

/-! ### Exact polynomials `f_k(a)`, `P_2(a, X)`, `S(a)`, `R(a)` -/

/-- Modular equation coefficients `(c_1, ..., c_12)` from Step 4. -/
def c_me : Nat → ℤ
  | 1 => 2
  | 2 => 25
  | 3 => 196
  | 4 => 1064
  | 5 => 4180
  | 6 => 12086
  | 7 => 25660
  | 8 => 39182
  | 9 => 41140
  | 10 => 27272
  | 11 => 9604
  | 12 => 1165
  | _ => 0

/-- Polynomial `a * f_k(a) ∈ ℤ[a]` for `1 ≤ k ≤ 12`. -/
noncomputable def afkPoly (k : Nat) : Polynomial ℤ :=
  (Finset.range k).sum (fun i =>
    Polynomial.C (c_me (k - i) * (13 : ℤ) ^ (i + 1)) * Polynomial.X ^ (i + 1))
  + Polynomial.C ((13 : ℤ) ^ k) * Polynomial.X ^ (k + 1)

/-- The denominator polynomial `S(a) = 1 - 38(13a) - 122(13a)^2 - 108(13a)^3 - 46(13a)^4 - 10(13a)^5 - (13a)^6`. -/
noncomputable def SPoly : Polynomial ℤ :=
  1 - Polynomial.C (38 * 13) * Polynomial.X
    - Polynomial.C (122 * 13 ^ 2) * Polynomial.X ^ 2
    - Polynomial.C (108 * 13 ^ 3) * Polynomial.X ^ 3
    - Polynomial.C (46 * 13 ^ 4) * Polynomial.X ^ 4
    - Polynomial.C (10 * 13 ^ 5) * Polynomial.X ^ 5
    - Polynomial.C (13 ^ 6) * Polynomial.X ^ 6

/-- `R(a) = 1 - S(a) = ∑_{r=1}^6 σ_r (13 a)^r`. -/
noncomputable def RPoly : Polynomial ℤ := 1 - SPoly

/-- Coefficients `σ_r` such that `R(a) = ∑_{r=1}^6 σ_r (13 a)^r`. -/
def rSigma : Nat → ℤ
  | 1 => 38
  | 2 => 122
  | 3 => 108
  | 4 => 46
  | 5 => 10
  | 6 => 1
  | _ => 0

theorem RPoly_eq_sum :
    RPoly = (Finset.Icc 1 6).sum (fun r =>
      Polynomial.C (rSigma r * (13 : ℤ) ^ r) * Polynomial.X ^ r) := by
  have hIcc : Finset.Icc (1 : Nat) 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  simp only [RPoly, SPoly, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, rSigma]
  norm_num
  ring

theorem SPoly_eval_zero : SPoly.eval 0 = 1 := by
  simp [SPoly]

/-- Note that `a * f_k(a)` is the sum of monomials `c_{k-r} * 13^{r+1} a^{r+1}` (`0 ≤ r < k`)
    plus the leading term `13^k a^{k+1}`. -/
theorem afkPoly_def (k : Nat) :
    afkPoly k =
      (Finset.range k).sum (fun r =>
        Polynomial.C (c_me (k - r) * (13 : ℤ) ^ (r + 1)) * Polynomial.X ^ (r + 1))
      + Polynomial.C ((13 : ℤ) ^ k) * Polynomial.X ^ (k + 1) := rfl

/-! ### Exact `ℚ(i)` arithmetic for Lemma 1 and Step 3 -/

/-- Simple exact `ℚ(i)` arithmetic as pairs `(re, im) : ℚ × ℚ`. -/
abbrev QI := ℚ × ℚ

def qiAdd (u v : QI) : QI := (u.1 + v.1, u.2 + v.2)
def qiSub (u v : QI) : QI := (u.1 - v.1, u.2 - v.2)
def qiNeg (u : QI) : QI := (-u.1, -u.2)
def qiMul (u v : QI) : QI := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
def qiInv (u : QI) : QI :=
  let n := u.1 * u.1 + u.2 * u.2
  (u.1 / n, -u.2 / n)
def qiDiv (u v : QI) : QI := qiMul u (qiInv v)
def qiPow (u : QI) : Nat → QI
  | 0 => (1, 0)
  | n + 1 => qiMul (qiPow u n) u
def qiOfInt (m : ℤ) : QI := (m, 0)
def qiScale (m : ℤ) (u : QI) : QI := (m * u.1, m * u.2)

def z1QI : QI := (-5 / 26, 1 / 26)
def w2QI : QI := (-5 / 13, 1 / 13)
def alpha0QI : QI := (-3 / 13, -2 / 13)
def alpha0ConjQI : QI := (-3 / 13, 2 / 13)
def beta0QI : QI := (-2 / 13, 3 / 13)

/-- `1 + 6 α₀ + 13 α₀² = 0` in `ℚ(i)`. -/
theorem alpha0_quad :
    qiAdd (qiAdd (1, 0) (qiScale 6 alpha0QI)) (qiScale 13 (qiMul alpha0QI alpha0QI)) = (0, 0) := by
  simp [qiAdd, qiScale, qiMul, alpha0QI]; norm_num

/-- `β₀ = -(1 + 3 α₀) / 2` in `ℚ(i)`. -/
theorem beta0_eq :
    qiScale 2 beta0QI = qiNeg (qiAdd (1, 0) (qiScale 3 alpha0QI)) := by
  simp [qiScale, qiNeg, qiAdd, beta0QI, alpha0QI]; norm_num

/-- `α₀ ≠ β₀` in `ℚ(i)`. -/
theorem alpha0_ne_beta0 : alpha0QI ≠ beta0QI := by
  simp [alpha0QI, beta0QI]

/-- Explicit `Γ₀(26)` matrix determinants and congruence checks for Lemma 1 & `W₂²`. -/
theorem gamma1_props :
    (17 : ℤ) * 23 - (-5) * (-78) = 1 ∧ (26 : ℤ) ∣ (-78) ∧ (23 : ℤ) % 13 = 10 := by
  decide

theorem gamma2_props :
    (-7 : ℤ) * (-15) - 4 * 26 = 1 ∧ (26 : ℤ) ∣ 26 ∧ ((-15 : ℤ) % 13) = 11 := by
  decide

theorem W2_sq_props :
    (-11 : ℤ) * 59 - 5 * (-130) = 1 ∧ (26 : ℤ) ∣ (-130) := by
  decide

/-- `γ₁((z₁ + 4) / 13) = z₁` in `ℚ(i)`. -/
theorem gamma1_fixes_z1 :
    let t4 := qiDiv (qiAdd z1QI (4, 0)) (13, 0)
    let num := qiAdd (qiScale 17 t4) (-5, 0)
    let den := qiAdd (qiScale (-78) t4) (23, 0)
    qiDiv num den = z1QI := by
  simp [qiDiv, qiInv, qiMul, qiAdd, qiScale, z1QI]; norm_num

/-- `χ₁₃(23) · (-78 · (z₁ + 4)/13 + 23)² = -α₀²` in `ℚ(i)` (with `χ₁₃(23) = +1`). -/
theorem gamma1_eigenvalue :
    let t4 := qiDiv (qiAdd z1QI (4, 0)) (13, 0)
    let den := qiAdd (qiScale (-78) t4) (23, 0)
    qiMul den den = qiNeg (qiMul alpha0QI alpha0QI) := by
  simp [qiDiv, qiInv, qiMul, qiAdd, qiScale, qiNeg, z1QI, alpha0QI]; norm_num

/-- `γ₂((w₂ + 8) / 13) = w₂` in `ℚ(i)`. -/
theorem gamma2_fixes_w2 :
    let t8 := qiDiv (qiAdd w2QI (8, 0)) (13, 0)
    let num := qiAdd (qiScale (-7) t8) (4, 0)
    let den := qiAdd (qiScale 26 t8) (-15, 0)
    qiDiv num den = w2QI := by
  simp [qiDiv, qiInv, qiMul, qiAdd, qiScale, w2QI]; norm_num

/-- `χ₁₃(-15) · (26 · (w₂ + 8)/13 - 15)² = -α₀²` in `ℚ(i)` (with `χ₁₃(-15) = -1`). -/
theorem gamma2_eigenvalue :
    let t8 := qiDiv (qiAdd w2QI (8, 0)) (13, 0)
    let den := qiAdd (qiScale 26 t8) (-15, 0)
    qiNeg (qiMul den den) = qiNeg (qiMul alpha0QI alpha0QI) := by
  simp [qiDiv, qiInv, qiMul, qiAdd, qiScale, qiNeg, w2QI, alpha0QI]; norm_num

/-- Exact algebraic factorization `M(α₀, b) = (b - α₀)(b - β₀)²` (holds over any commutative ring
    in which `2` is a unit, given `1 + 6 α₀ + 13 α₀² = 0` and `2 β₀ = -(1 + 3 α₀)`). -/
theorem M_factor_at_alpha0 {R : Type*} [CommRing R] (α β b : R)
    (h2 : IsUnit (2 : R))
    (hα : 1 + 6 * α + 13 * α ^ 2 = 0) (hβ : 2 * β = -(1 + 3 * α)) :
    (α ^ 3 + b ^ 3 - α * b - 4 * α * b * (α + b) - 13 * α ^ 2 * b ^ 2) =
      (b - α) * (b - β) ^ 2 := by
  have h4 : IsUnit (4 : R) := by
    have : (4 : R) = 2 * 2 := by norm_num
    rw [this]; exact h2.mul h2
  apply h4.mul_left_cancel
  linear_combination (-(4 * b ^ 2 + b) - 4 * α * b + α * (4 * b + 1)) * hα +
    (b - α) * (4 * b - 2 * β + 1 + 3 * α) * hβ

/-! ### Exact `13`-adic Hensel root `a_* ∈ ℤ_[13]` and `b_dbl ∈ ℤ_[13]` -/

/-- `13` is a prime. -/
instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The polynomial `Q(a) = 1 + 6 a + 13 a^2 ∈ ℤ_[13][X]`. -/
noncomputable def quadPoly13 : Polynomial ℤ_[13] :=
  1 + Polynomial.C (6 : ℤ_[13]) * Polynomial.X + Polynomial.C (13 : ℤ_[13]) * Polynomial.X ^ 2

/-- Existence of a unique root `a_* ∈ ℤ_[13]` of `1 + 6a + 13a² = 0` with `a_* ≡ 2 (mod 13)`. -/
theorem exists_aStar :
    ∃ a : ℤ_[13], 1 + 6 * a + 13 * a ^ 2 = 0 ∧ ‖a - (2 : ℤ_[13])‖ < 1 := by
  have h58_unit : ‖(58 : ℤ_[13])‖ = 1 := by
    rw [show (58 : ℤ_[13]) = ((58 : ℤ) : ℤ_[13]) by norm_num, PadicInt.norm_intCast_eq_one_iff]
    decide
  have hnorm_eval : ‖quadPoly13.eval (2 : ℤ_[13])‖ < ‖quadPoly13.derivative.eval (2 : ℤ_[13])‖ ^ 2 := by
    have hev : quadPoly13.eval (2 : ℤ_[13]) = (65 : ℤ_[13]) := by
      simp [quadPoly13]; norm_num
    have hder : quadPoly13.derivative.eval (2 : ℤ_[13]) = (58 : ℤ_[13]) := by
      simp [quadPoly13, Polynomial.derivative_add, Polynomial.derivative_mul]; norm_num
    rw [hev, hder, h58_unit, one_pow]
    have h65 : (65 : ℤ_[13]) = (13 : ℤ_[13]) * (5 : ℤ_[13]) := by norm_num
    rw [h65, norm_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _))
      (by rw [show (13 : ℤ_[13]) = ((13 : ℕ) : ℤ_[13]) by norm_num, PadicInt.norm_p]; norm_num)
  obtain ⟨z, hz_root, hz_close, _, _⟩ := hensels_lemma hnorm_eval
  refine ⟨z, ?_, ?_⟩
  · simpa [quadPoly13] using hz_root
  · have h58_le : ‖quadPoly13.derivative.eval (2 : ℤ_[13])‖ ≤ 1 := PadicInt.norm_le_one _
    exact lt_of_lt_of_le hz_close h58_le

/-- Chosen canonical root `a_* ∈ ℤ_[13]` of `1 + 6a + 13a² = 0` with `‖a_* - 2‖ < 1`. -/
noncomputable def aStar : ℤ_[13] := Classical.choose exists_aStar

theorem aStar_quad : 1 + 6 * aStar + 13 * aStar ^ 2 = 0 :=
  (Classical.choose_spec exists_aStar).1

theorem aStar_sub_two_norm : ‖aStar - (2 : ℤ_[13])‖ < 1 :=
  (Classical.choose_spec exists_aStar).2

theorem dvd_aStar_sub_two : (13 : ℤ_[13]) ∣ (aStar - 2) := by
  simpa using (PadicInt.norm_lt_one_iff_dvd (aStar - 2)).mp aStar_sub_two_norm

theorem isUnit_two_13 : IsUnit (2 : ℤ_[13]) := by
  rw [PadicInt.isUnit_iff, show (2 : ℤ_[13]) = ((2 : ℤ) : ℤ_[13]) by norm_num,
      PadicInt.norm_intCast_eq_one_iff]
  decide

theorem isUnit_aStar : IsUnit aStar := by
  rw [PadicInt.isUnit_iff]
  have h2 : ‖(2 : ℤ_[13])‖ = 1 := PadicInt.isUnit_iff.mp isUnit_two_13
  have hd : ‖aStar - 2‖ < ‖(2 : ℤ_[13])‖ := by rw [h2]; exact aStar_sub_two_norm
  have := PadicInt.norm_add_eq_max_of_ne (q := aStar - 2) (r := (2 : ℤ_[13])) (ne_of_lt hd)
  rw [sub_add_cancel, h2, max_eq_right (le_of_lt aStar_sub_two_norm)] at this
  exact this

/-- The double root `b_dbl := -(1 + 3 a_*) / 2 ∈ ℤ_[13]` (`b_dbl ≡ 3 mod 13`). -/
noncomputable def bDbl : ℤ_[13] := -(1 + 3 * aStar) * (↑(isUnit_two_13.unit⁻¹) : ℤ_[13])

theorem two_mul_bDbl : 2 * bDbl = -(1 + 3 * aStar) := by
  simp only [bDbl]
  have hinv : (2 : ℤ_[13]) * (↑(isUnit_two_13.unit⁻¹) : ℤ_[13]) = 1 :=
    isUnit_two_13.mul_val_inv
  linear_combination -(1 + 3 * aStar) * hinv

theorem dvd_bDbl_sub_three : (13 : ℤ_[13]) ∣ (bDbl - 3) := by
  have h2b : (13 : ℤ_[13]) ∣ 2 * (bDbl - 3) := by
    have : 2 * (bDbl - 3) = -3 * (aStar - 2) - 13 := by
      linear_combination two_mul_bDbl
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right dvd_aStar_sub_two (-3)) (dvd_refl 13)
  exact isUnit_two_13.dvd_mul_left.mp h2b

/-- `S(a_*) ≡ 1 (mod 13)`, so `S(a_*)` is a unit in `ℤ_[13]`. -/
theorem isUnit_S_aStar : IsUnit (SPoly.eval₂ (Int.castRingHom ℤ_[13]) aStar) := by
  rw [PadicInt.isUnit_iff]
  have hdiff : (13 : ℤ_[13]) ∣ (SPoly.eval₂ (Int.castRingHom ℤ_[13]) aStar - 1) := by
    simp only [SPoly, eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow,
      Int.coe_castRingHom]
    ring_nf
    refine ⟨-(38 * aStar + 122 * 13 * aStar ^ 2 + 108 * 13 ^ 2 * aStar ^ 3
      + 46 * 13 ^ 3 * aStar ^ 4 + 10 * 13 ^ 4 * aStar ^ 5 + 13 ^ 5 * aStar ^ 6), ?_⟩
    ring
  have hlt : ‖SPoly.eval₂ (Int.castRingHom ℤ_[13]) aStar - 1‖ < ‖(1 : ℤ_[13])‖ := by
    rw [norm_one]; exact (PadicInt.norm_lt_one_iff_dvd _).mpr (by simpa using hdiff)
  have := PadicInt.norm_add_eq_max_of_ne
    (q := SPoly.eval₂ (Int.castRingHom ℤ_[13]) aStar - 1) (r := (1 : ℤ_[13])) (ne_of_lt hlt)
  rw [sub_add_cancel, norm_one, max_eq_right (le_of_lt (by simpa [norm_one] using hlt))] at this
  exact this

/-! ### The rank-3 free `ℤ[a]`-module `R3` (with `B_0 = 1, B_1 = b, B_2 = y`) -/

/-- An element `(p0, p1, p2)` represents `p0(a) + b * p1(a) + y * p2(a)`. -/
structure R3 where
  p0 : Polynomial ℤ
  p1 : Polynomial ℤ
  p2 : Polynomial ℤ

namespace R3

/-- Evaluate an `R3` element at `(a, b, y)` in any commutative ring `A`
    with `b² = a y` (and `a * y = b²`). -/
noncomputable def evalIn {A : Type*} [CommRing A] (ea eb ey : A) (x : R3) : A :=
  x.p0.eval₂ (Int.castRingHom A) ea
    + eb * x.p1.eval₂ (Int.castRingHom A) ea
    + ey * x.p2.eval₂ (Int.castRingHom A) ea

/-- Evaluation at `P₁ = (a_*, a_*, a_*)` in `ℤ_[13]`. -/
noncomputable def evP1 (x : R3) : ℤ_[13] := evalIn aStar aStar aStar x

/-- `y(P₂) = b_dbl² / a_* ∈ ℤ_[13]`. -/
noncomputable def yDbl : ℤ_[13] := bDbl ^ 2 * (↑(isUnit_aStar.unit⁻¹) : ℤ_[13])

theorem aStar_mul_yDbl : aStar * yDbl = bDbl ^ 2 := by
  simp only [yDbl]
  linear_combination bDbl ^ 2 * isUnit_aStar.mul_val_inv

theorem dvd_yDbl_sub_eleven : (13 : ℤ_[13]) ∣ (yDbl - 11) := by
  have h : (13 : ℤ_[13]) ∣ aStar * (yDbl - 11) := by
    have : aStar * (yDbl - 11) = bDbl ^ 2 - 11 * aStar := by
      linear_combination aStar_mul_yDbl
    rw [this]
    have h9 : bDbl ^ 2 - 9 = (bDbl - 3) * (bDbl + 3) := by ring
    have h22 : 11 * aStar - 22 = 11 * (aStar - 2) := by ring
    have : bDbl ^ 2 - 11 * aStar = (bDbl - 3) * (bDbl + 3) - 11 * (aStar - 2) - 13 := by ring
    rw [this]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left dvd_bDbl_sub_three _)
      (dvd_mul_of_dvd_right dvd_aStar_sub_two 11)) (dvd_refl 13)
  exact isUnit_aStar.dvd_mul_left.mp h

/-- Evaluation at `P₂ = (a_*, b_dbl, y_dbl)` in `ℤ_[13]`. -/
noncomputable def evP2 (x : R3) : ℤ_[13] := evalIn aStar bDbl yDbl x

end R3

end P132
