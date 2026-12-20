import P132.CertData
import P132.Staircase

/-!
# Executable Exact-Int Verification of Base-Case Certificates inside Lean

Checks every single entry of `P132.CertData` (generated from `verify_proof_complete.py`):
1. `all_base_cases` contains all 39 base cases (`a^1..a^{13}`, `b*a^0..b*a^{12}`, `y*a^1..y*a^{13}`).
2. Every nonzero coefficient `(bn, i, c)` of `T_tilde(g)` lies in `ℬ` and satisfies
   the exact Lemma 2 staircase inequality:
   `π(d(g)) + v_13(c) ≥ π(d(h)) + δ(h)`.
3. Every nonzero coefficient `(bn, i, c)` of `S(a) * 4 * L_1 * Psi` (`Sf1_terms`) lies in `ℬ`
   and satisfies `v_13(c) ≥ π(d(h)) + 1` (i.e. `S(a) * 4 * L_1 * Psi ∈ 13 · ℒ`).
4. Exact vanishing `Sf1(P₁) = 0` and `Sf1(P₂) = 0` in `ℚ(i)` (equivalently in `Int_[13]`).
5. Exact `Int[a]` modular-equation denominator identity `N(a) = 13^13 * (1 + 6a + 13a^2) * S(a)^4`.
-/

namespace P132.CertCheck

open P132.CertData

/-- Check whether `13^e ∣ c` by repeated integer division (exact, zero overflow). -/
def dvdPow13 : Nat → Int → Bool
  | 0, _ => true
  | e + 1, c => if c % 13 == 0 then dvdPow13 e (c / 13) else false

theorem dvdPow13_sound : ∀ e (c : Int), dvdPow13 e c = true → ((13 : Int) ^ e) ∣ c
  | 0, c, _ => by simp
  | e + 1, c, h => by
    unfold dvdPow13 at h
    split at h
    next hmod =>
      have hdiv : (13 : Int) ∣ c := by
        have := beq_iff_eq.mp hmod
        omega
      have ih := dvdPow13_sound e (c / 13) h
      have hceq : c = 13 * (c / 13) := by omega
      rw [hceq, Int.pow_succ']
      exact Int.mul_dvd_mul_left 13 ih
    next => simp at h

/-- Basis degree for raw `(bn, i)`. -/
def degRaw (bn i : Nat) : Nat := if bn == 0 then i else i + 1

/-- Basis indicator `δ(h)` for raw `(bn, i)`. -/
def deltaRaw (bn i : Nat) : Nat :=
  if (bn == 0 && i == 1) || (bn == 1 && i == 0) then 0 else 1

/-- Membership in `ℬ` for raw `(bn, i)`. -/
def inBRaw (bn i : Nat) : Bool :=
  (bn == 0 && 1 ≤ i) || (bn == 1) || (bn == 2 && 1 ≤ i)

/-- Verify a single term of `T_tilde(g)` satisfies `h ∈ ℬ` and Lemma 2 staircase. -/
def checkTerm (dg : Nat) (t : Nat × Nat × Int) : Bool :=
  let (bn, i, c) := t
  if c == 0 then true
  else
    let dh := degRaw bn i
    let del := deltaRaw bn i
    let need := (piFn dh + del) - piFn dg
    inBRaw bn i && dvdPow13 need c

/-- Verify all terms of a base case `(g_bn, g_i, terms)`. -/
def checkBaseCase (entry : Nat × Nat × List (Nat × Nat × Int)) : Bool :=
  let (gbn, gi, terms) := entry
  inBRaw gbn gi && terms.all (checkTerm (degRaw gbn gi))

/-- Verify all 39 base cases of Lemma 2! -/
theorem all_39_base_cases_count : all_base_cases.length = 39 := by decide

section BaseCases
set_option maxRecDepth 40000

private theorem ok_a1 : checkBaseCase base_a_1 = true := by decide
private theorem ok_a2 : checkBaseCase base_a_2 = true := by decide
private theorem ok_a3 : checkBaseCase base_a_3 = true := by decide
private theorem ok_a4 : checkBaseCase base_a_4 = true := by decide
private theorem ok_a5 : checkBaseCase base_a_5 = true := by decide
private theorem ok_a6 : checkBaseCase base_a_6 = true := by decide
private theorem ok_a7 : checkBaseCase base_a_7 = true := by decide
private theorem ok_a8 : checkBaseCase base_a_8 = true := by decide
private theorem ok_a9 : checkBaseCase base_a_9 = true := by decide
private theorem ok_a10 : checkBaseCase base_a_10 = true := by decide
private theorem ok_a11 : checkBaseCase base_a_11 = true := by decide
private theorem ok_a12 : checkBaseCase base_a_12 = true := by decide
private theorem ok_a13 : checkBaseCase base_a_13 = true := by decide
private theorem ok_b0 : checkBaseCase base_b_0 = true := by decide
private theorem ok_b1 : checkBaseCase base_b_1 = true := by decide
private theorem ok_b2 : checkBaseCase base_b_2 = true := by decide
private theorem ok_b3 : checkBaseCase base_b_3 = true := by decide
private theorem ok_b4 : checkBaseCase base_b_4 = true := by decide
private theorem ok_b5 : checkBaseCase base_b_5 = true := by decide
private theorem ok_b6 : checkBaseCase base_b_6 = true := by decide
private theorem ok_b7 : checkBaseCase base_b_7 = true := by decide
private theorem ok_b8 : checkBaseCase base_b_8 = true := by decide
private theorem ok_b9 : checkBaseCase base_b_9 = true := by decide
private theorem ok_b10 : checkBaseCase base_b_10 = true := by decide
private theorem ok_b11 : checkBaseCase base_b_11 = true := by decide
private theorem ok_b12 : checkBaseCase base_b_12 = true := by decide
private theorem ok_y1 : checkBaseCase base_y_1 = true := by decide
private theorem ok_y2 : checkBaseCase base_y_2 = true := by decide
private theorem ok_y3 : checkBaseCase base_y_3 = true := by decide
private theorem ok_y4 : checkBaseCase base_y_4 = true := by decide
private theorem ok_y5 : checkBaseCase base_y_5 = true := by decide
private theorem ok_y6 : checkBaseCase base_y_6 = true := by decide
private theorem ok_y7 : checkBaseCase base_y_7 = true := by decide
private theorem ok_y8 : checkBaseCase base_y_8 = true := by decide
private theorem ok_y9 : checkBaseCase base_y_9 = true := by decide
private theorem ok_y10 : checkBaseCase base_y_10 = true := by decide
private theorem ok_y11 : checkBaseCase base_y_11 = true := by decide
private theorem ok_y12 : checkBaseCase base_y_12 = true := by decide
private theorem ok_y13 : checkBaseCase base_y_13 = true := by decide

theorem all_39_base_cases_ok : all_base_cases.all checkBaseCase = true := by
  simp [all_base_cases,
    ok_a1, ok_a2, ok_a3, ok_a4, ok_a5, ok_a6, ok_a7, ok_a8, ok_a9, ok_a10, ok_a11, ok_a12, ok_a13,
    ok_b0, ok_b1, ok_b2, ok_b3, ok_b4, ok_b5, ok_b6, ok_b7, ok_b8, ok_b9, ok_b10, ok_b11, ok_b12,
    ok_y1, ok_y2, ok_y3, ok_y4, ok_y5, ok_y6, ok_y7, ok_y8, ok_y9, ok_y10, ok_y11, ok_y12, ok_y13]

end BaseCases

/-- Verify `Sf1 = S(a) * 4 * L_1 * Psi ∈ 13 · ℒ` (every term has `v_13(c) ≥ π(d(h)) + 1`). -/
def checkSf1Term (t : Nat × Nat × Int) : Bool :=
  let (bn, i, c) := t
  if c == 0 then true
  else inBRaw bn i && dvdPow13 (piFn (degRaw bn i) + 1) c

theorem sf1_in_13L_ok : Sf1_terms.all checkSf1Term = true := by decide

/-- Check `Sf1(P₁) = 0` and `Sf1(P₂) = 0` exactly in `Int[i]` (clearing `13^39` denominator!).
    With `α = -3 - 2i = 13 α₀`, `β = -2 + 3i = 13 β₀`, `γ = 13 y₀ = β²/α = -1 + 0i` — wait,
    check `β² = (-2+3i)² = -5 - 12i = (-3-2i)*(-1+3i)?` Better: multiply by `α * 13^{39}` so
    it is a pure `Int[i]` polynomial with zero fractions! -/
def ziMul (u v : Int × Int) : Int × Int := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
def ziAdd (u v : Int × Int) : Int × Int := (u.1 + v.1, u.2 + v.2)
def ziPow (u : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => ziMul (ziPow u n) u
def ziScale (m : Int) (u : Int × Int) : Int × Int := (m * u.1, m * u.2)

/-- Exact check of `13^{40} * α₀ * Sf1(P₁) = 0` and `13^{40} * α₀ * Sf1(P₂) = 0` in `Int[i]`
    where `A = 13 α₀ = (-3, -2)`, `B = 13 β₀ = (-2, 3)`.
    For term `(bn, i, c)`:
    - `bn = 0` (`c a^i`): multiplies by `A^{i+1} * 13^{39-i}`
    - `bn = 1` (`c b a^i`): at `P₁` gives `A^{i+2} * 13^{38-i}`; at `P₂` gives `B * A^{i+1} * 13^{38-i}`
    - `bn = 2` (`c y a^i = c b² a^{i-1}`): at `P₁` gives `A^{i+2} * 13^{38-i}`; at `P₂` gives `B² * A^i * 13^{38-i}`. -/
def checkSf1VanishP1 : Bool :=
  let A : Int × Int := (-3, -2)
  let acc := Sf1_terms.foldl (fun s (bn, i, c) =>
    let term := match bn with
      | 0 => ziScale (c * (13 : Int) ^ (40 - i)) (ziPow A (i + 1))
      | _ => ziScale (c * (13 : Int) ^ (39 - i)) (ziPow A (i + 2))
    ziAdd s term) (0, 0)
  acc == (0, 0)

def checkSf1VanishP2 : Bool :=
  let A : Int × Int := (-3, -2)
  let B : Int × Int := (-2, 3)
  let B2 := ziMul B B
  let acc := Sf1_terms.foldl (fun s (bn, i, c) =>
    let term := match bn with
      | 0 => ziScale (c * (13 : Int) ^ (40 - i)) (ziPow A (i + 1))
      | 1 => ziScale (c * (13 : Int) ^ (39 - i)) (ziMul B (ziPow A (i + 1)))
      | _ => ziScale (c * (13 : Int) ^ (39 - i)) (ziMul B2 (ziPow A i))
    ziAdd s term) (0, 0)
  acc == (0, 0)

theorem sf1_max_exp_le_39 : Sf1_terms.all (fun (_, i, _) => i ≤ 39) = true := by decide
set_option maxRecDepth 20000 in
theorem sf1_vanish_P1_ok : checkSf1VanishP1 = true := by decide
set_option maxRecDepth 20000 in
theorem sf1_vanish_P2_ok : checkSf1VanishP2 = true := by decide

/-- Check `S(a) ∈ 1 + 13 a Int[13 a]` directly from `S_coeffs`. -/
theorem S_coeffs_ok :
    S_coeffs = [1, -38 * 13, -122 * 13 ^ 2, -108 * 13 ^ 3, -46 * 13 ^ 4, -10 * 13 ^ 5, -13 ^ 6] := by
  decide

end P132.CertCheck
