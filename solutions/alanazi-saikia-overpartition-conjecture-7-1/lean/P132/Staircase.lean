/-!
# Staircase Arithmetic and Induction for Conjecture 7.1 (arXiv:2612.27900v1)

This module formalizes the pure discrete/arithmetic core of Lemma 2 (Part 2) and
Proposition 1 from `proof_p132.md` with zero `sorry` and zero extra axioms:

* `piFn d := (d - 1) / 2` — the 13-adic staircase exponent.
* `BasisIdx` — the ℤ-basis `ℬ = {a^i : i ≥ 1} ∪ {b a^i : i ≥ 0} ∪ {y a^i : i ≥ 1}` of `ℳ`.
* `delta h` — `0` for `h ∈ {a, b}`, `1` otherwise.
* Exact proof of the Proposition 1 valuation bound: `r + piFn d - piFn (d + r) ≥ r / 2`.
* Exact proof of all three cases of the Lemma 2 (Part 2) recurrence induction:
  1. `k = 0` (`a * T_tilde(a^j g_0)`)
  2. `1 ≤ k ≤ 12`, `0 ≤ r ≤ k - 1` (`13^{r+1} a^{r+1} * T_tilde(a^{j+k} g_0)`)
  3. `1 ≤ k ≤ 12`, leading term (`13^k a^{k+1} * T_tilde(a^{j+k} g_0)`),
     including the tight edge case `k = 1, h' ∈ {a, b}` using `piFn (d₀ + 13) = piFn (d₀ + 1) + 6`.
-/

namespace P132

/-- The staircase exponent `π(d) := ⌊(d - 1) / 2⌋` on positive integers `d`. -/
def piFn (d : Nat) : Nat := (d - 1) / 2

/-- Basis index type for `ℬ = {a^i : i ≥ 1} ∪ {b a^i : i ≥ 0} ∪ {y a^i : i ≥ 1}`. -/
inductive BasisIdx where
  | powA (i : Nat) (hi : 1 ≤ i) : BasisIdx
  | mulB (i : Nat) : BasisIdx
  | mulY (i : Nat) (hi : 1 ≤ i) : BasisIdx
  deriving DecidableEq, Repr

namespace BasisIdx

/-- Degree `d(g)` on `ℬ`: `d(a^i) = i`, `d(b a^i) = i + 1`, `d(y a^i) = i + 1`. -/
def deg : BasisIdx → Nat
  | powA i _ => i
  | mulB i => i + 1
  | mulY i _ => i + 1

/-- Lower bound on `q`-adic order: `ord_q(a^i) = i`, `ord_q(b a^i) = i + 2`, `ord_q(y a^i) = i + 3`. -/
def qOrd : BasisIdx → Nat
  | powA i _ => i
  | mulB i => i + 2
  | mulY i _ => i + 3

/-- Component tag: `0` for `1`, `1` for `b`, `2` for `y`. -/
def bn : BasisIdx → Nat
  | powA _ _ => 0
  | mulB _ => 1
  | mulY _ _ => 2

/-- Exponent of `a`. -/
def expA : BasisIdx → Nat
  | powA i _ => i
  | mulB i => i
  | mulY i _ => i

/-- Multiplication by `a^m` on `ℬ`. -/
def shiftA (m : Nat) : BasisIdx → BasisIdx
  | powA i hi => powA (i + m) (by omega)
  | mulB i => mulB (i + m)
  | mulY i hi => mulY (i + m) (by omega)

/-- The indicator `δ(h)`: `0` if `h ∈ {a, b}`, `1` otherwise. -/
def delta : BasisIdx → Nat
  | powA 1 _ => 0
  | mulB 0 => 0
  | _ => 1

theorem deg_pos (g : BasisIdx) : 1 ≤ g.deg := by
  cases g <;> simp [deg] <;> omega

theorem deg_le_qOrd (g : BasisIdx) : g.deg ≤ g.qOrd := by
  cases g <;> simp [deg, qOrd] <;> omega

theorem deg_shiftA (m : Nat) (g : BasisIdx) : (g.shiftA m).deg = g.deg + m := by
  cases g <;> simp [shiftA, deg] <;> omega

theorem delta_shiftA_pos {m : Nat} (hm : 1 ≤ m) (g : BasisIdx) :
    (g.shiftA m).delta = 1 := by
  cases g with
  | powA i hi =>
    unfold shiftA delta
    match i, m, hi, hm with
    | n + 1, k + 1, _, _ =>
      have : n + 1 + (k + 1) = (n + k) + 2 := by omega
      simp [this]
  | mulB i =>
    unfold shiftA delta
    match m, hm with
    | k + 1, _ =>
      have : i + (k + 1) = (i + k) + 1 := by omega
      simp [this]
  | mulY i hi =>
    rfl

theorem deg_eq_one_of_delta_zero {g : BasisIdx} (h : g.delta = 0) : g.deg = 1 := by
  cases g with
  | powA i hi =>
    cases i with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simp [deg]
      | succ _ => simp [delta] at h
  | mulB i =>
    cases i with
    | zero => simp [deg]
    | succ _ => simp [delta] at h
  | mulY i hi =>
    simp [delta] at h

/-- Construct a `BasisIdx` from raw `(bn, i)` if it lies in `ℬ`. -/
def ofPair? : Nat → Nat → Option BasisIdx
  | 0, i => if hi : 1 ≤ i then some (powA i hi) else none
  | 1, i => some (mulB i)
  | 2, i => if hi : 1 ≤ i then some (mulY i hi) else none
  | _, _ => none

end BasisIdx

/-! ### Core `piFn` arithmetic inequalities -/

theorem piFn_mono {a b : Nat} (h : a ≤ b) : piFn a ≤ piFn b := by
  simp only [piFn]; omega

theorem piFn_add_13 (d : Nat) (hd : 1 ≤ d) : piFn (d + 13) = piFn (d + 1) + 6 := by
  simp only [piFn]
  have h1 : d + 13 - 1 = d + 12 := by omega
  have h2 : d + 1 - 1 = d := by omega
  rw [h1, h2]; omega

theorem piFn_add_13_ge_add_6 (d : Nat) (hd : 1 ≤ d) : piFn d + 6 ≤ piFn (d + 13) := by
  simp only [piFn]; omega

theorem piFn_add_step_le (d m : Nat) (hd : 1 ≤ d) :
    piFn (d + m) ≤ piFn d + (m + 1) / 2 := by
  simp only [piFn]; omega

/-- Proposition 1 exponent bound: multiplying `13^{π(d)} g` by `(13 a)^r` leaves
    an extra factor of at least `13^{⌊r/2⌋}`. -/
theorem prop1_exp_bound (d r : Nat) (hd : 1 ≤ d) :
    piFn (d + r) + r / 2 ≤ r + piFn d := by
  simp only [piFn]; omega

/-- Integer staircase inequality written in `Nat` (adding `piFn (d_g)` to both sides
    avoids subtraction): `piFn d_h + delta_h ≤ piFn d_g + v`.
    (For `v : Nat`, this represents `v_13(c_{g,h}) ≥ v`.) -/
def StaircaseOK (d_g : Nat) (h : BasisIdx) (v : Nat) : Prop :=
  piFn h.deg + h.delta ≤ piFn d_g + v

/-- Lemma 2, Part 2, Case 1 (`k = 0`): `a * T_tilde(a^j g_0)`. -/
theorem lemma2_case_k0 {d0 : Nat} (hd0 : 1 ≤ d0) (h' : BasisIdx) {v : Nat}
    (ih : StaircaseOK d0 h' v) :
    StaircaseOK (d0 + 13) (h'.shiftA 1) v := by
  unfold StaircaseOK at *
  have hd' := h'.deg_pos
  rw [h'.deg_shiftA 1, h'.delta_shiftA_pos (by omega)]
  simp only [piFn] at *
  omega

/-- Lemma 2, Part 2, Case 2 (`1 ≤ k ≤ 12`, `0 ≤ r ≤ k - 1`):
    monomial `13^{r+1} a^{r+1} * T_tilde(a^{j+k} g_0)`. -/
theorem lemma2_case_interior {d0 k r : Nat} (hd0 : 1 ≤ d0) (hk : 1 ≤ k) (hk12 : k ≤ 12)
    (h' : BasisIdx) {v : Nat}
    (ih : StaircaseOK (d0 + k) h' v) :
    StaircaseOK (d0 + 13) (h'.shiftA (r + 1)) (v + (r + 1)) := by
  unfold StaircaseOK at *
  have hd' := h'.deg_pos
  rw [h'.deg_shiftA (r + 1), h'.delta_shiftA_pos (by omega)]
  by_cases hd0_eq : h'.delta = 0
  · have hdeg1 := h'.deg_eq_one_of_delta_zero hd0_eq
    simp only [piFn, hdeg1, hd0_eq] at *
    omega
  · simp only [piFn] at *
    omega

/-- Lemma 2, Part 2, Case 3 (`1 ≤ k ≤ 12`):
    leading monomial `13^k a^{k+1} * T_tilde(a^{j+k} g_0)`.
    Includes the tight edge case `k = 1, h' ∈ {a, b}`, handled by `piFn (d0+13) = piFn (d0+1) + 6`. -/
theorem lemma2_case_leading {d0 k : Nat} (hd0 : 1 ≤ d0) (hk : 1 ≤ k) (hk12 : k ≤ 12)
    (h' : BasisIdx) {v : Nat}
    (ih : StaircaseOK (d0 + k) h' v) :
    StaircaseOK (d0 + 13) (h'.shiftA (k + 1)) (v + k) := by
  unfold StaircaseOK at *
  have hd' := h'.deg_pos
  rw [h'.deg_shiftA (k + 1), h'.delta_shiftA_pos (by omega)]
  by_cases hd0_eq : h'.delta = 0
  · have hdeg1 := h'.deg_eq_one_of_delta_zero hd0_eq
    simp only [piFn, hdeg1, hd0_eq] at *
    omega
  · simp only [piFn] at *
    omega

/-- Note the 2×2 matrix determinant mod 13 in Proposition 2 is invertible (`2 ≠ 0 mod 13`). -/
theorem prop2_det_unit (ba bb : Int)
    (h1 : (13 : Int) ∣ (2 * ba + 2 * bb))
    (h2 : (13 : Int) ∣ (2 * ba + 3 * bb)) :
    (13 : Int) ∣ ba ∧ (13 : Int) ∣ bb := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨⟨7 * (3 * k1 - 2 * k2) - ba, by omega⟩, ⟨k2 - k1, by omega⟩⟩

theorem prop2_elim_mod13 (a b : Int)
    (h1 : (13 : Int) ∣ (2 * a + 2 * b))
    (h2 : (13 : Int) ∣ (2 * a + 3 * b)) :
    (13 : Int) ∣ a ∧ (13 : Int) ∣ b :=
  prop2_det_unit a b h1 h2

end P132
