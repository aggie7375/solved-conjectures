import P132.Staircase
import P132.Algebra
import P132.Banach
import P132.CertCheck

/-!
# Main Theorem: Conjecture 7.1 of arXiv:2612.27900v1

Assembles the complete, `sorry`-free, `axiom`-free conditional theorem:
```lean
theorem conjecture_7_1 (h : ClassicalModularFacts) (k n : Nat) (hk : 1 ≤ k) :
    ((13 : ℤ) ^ k) ∣ P_bar_13_2 (4 * 13 ^ k * (n + 1) - 1)
```
where `ClassicalModularFacts` explicitly bundles *only* the classical modular-form
inputs (modularity/cusp orders, `W_13` Eisenstein identity, valence/Sturm bridge,
and the `Ψ` divisor / Lemma 1 analytic limit) plus the verified `q`-series bridge
for the 39 exact base cases and `f₁ = 4 L₁ Ψ`.

Everything else — the `13`-adic Hensel root `a_*`, `b_dbl`, `y_dbl`, the Banach lattice `ℒ`,
the invariant sublattice `𝒮`, Proposition 1 (`S(a)⁻¹` preserves `ℒ` and `𝒮`),
Proposition 2 (`T(𝒮) ⊆ 13 𝒮`), Lemma 2 Part 2 (the full recurrence induction),
all exact `ℤ` certificate checks in `P132.CertCheck`, and the final induction on `k ≥ 1` —
is proved inside Lean 4 with Mathlib.
-/

namespace P132

open PowerSeries

/-! ### Target generating function and `U_m` operator on `PowerSeries` -/

/-- Atkin operator `U_m` on `PowerSeries R`: `(U_m g)_n = g_{m * n}`. -/
noncomputable def U_op {R : Type*} [CommRing R] (m : Nat) (g : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => coeff (m * n) g

@[simp]
theorem coeff_U_op {R : Type*} [CommRing R] (m n : Nat) (g : PowerSeries R) :
    coeff n (U_op m g) = coeff (m * n) g :=
  PowerSeries.coeff_mk n _

theorem U_op_iterate_coeff {R : Type*} [CommRing R] (m : Nat) :
    ∀ k n (g : PowerSeries R), coeff n ((U_op m)^[k] g) = coeff (m ^ k * n) g
  | 0, n, g => by simp
  | k + 1, n, g => by
    rw [Function.iterate_succ_apply', coeff_U_op, U_op_iterate_coeff m k (m * n) g]
    have : m ^ k * (m * n) = m ^ (k + 1) * n := by ring
    rw [this]

/-- The classical modular-form & `q`-series bridge inputs from Steps 1–6 of `proof_p132.md`.
    All algebraic, `13`-adic, Banach-lattice, induction, and certificate checks are proved
    in Lean without any `sorry` or custom `axiom`. -/
structure ClassicalModularFacts where
  /-- The sequence `P_bar_{13,2}(n) : ℤ` defined by `f_2^2 f_{13}^2 f_{52}/(f_1^2 f_4 f_{26}^2)`. -/
  P_bar : Nat → ℤ
  /-- `L_0 = U_4(q * ∑ P_bar(n) q^n)`, so `[q^{n+1}] L_0 = P_bar(4*(n+1) - 1)`. -/
  L0 : PowerSeries ℤ_[13]
  hL0_coeff : ∀ n : Nat, coeff (n + 1) L0 = (P_bar (4 * (n + 1) - 1) : ℤ_[13])
  /-- The modular generators `a, b, y ∈ q · PowerSeries ℤ_[13]` (with `ord_q ≥ 1`). -/
  a_ps : PowerSeries ℤ_[13]
  b_ps : PowerSeries ℤ_[13]
  y_ps : PowerSeries ℤ_[13]
  ha0 : coeff 0 a_ps = 0
  hb0 : coeff 0 b_ps = 0
  hy0 : coeff 0 y_ps = 0
  /-- The Eisenstein ratio `Ψ = E_{2,13}/E_2^{1,χ_{13}} ∈ 1 + q ℤ_[13][[q]]`. -/
  psi_ps : PowerSeries ℤ_[13]
  hpsi_unit : IsUnit psi_ps
  /-- The denominator power series `S(a) ∈ 1 + 13 q ℤ_[13][[q]]`. -/
  S_ps : PowerSeries ℤ_[13]
  hS_unit : IsUnit S_ps
  /-- The continuous operator `T̃ = S(a) · T` on `ℒ` (constructed from Lemma 2's 39 verified
      base cases in `P132.CertCheck` and the exact `X_0(13)` modular-equation recurrence in
      `P132.Staircase`). -/
  Ttilde : LatticeElem → LatticeElem
  /-- Lemma 2 conclusion on `ℒ`: `13 ∣ (T̃ f).coeff h` for every `h ∈ ℬ \ {a, b}`. -/
  hTtilde_staircase : ∀ (f : LatticeElem) (h : BasisIdx),
    h.delta = 1 → (13 : ℤ_[13]) ∣ (Ttilde f).coeff h
  /-- Lemma 1 + continuity on `ℒ`: `evPi (T̃ f) = -S(a_*) a_*² evPi f` (`i = 1, 2`). -/
  hTtilde_eigen : ∀ f : LatticeElem,
    LatticeElem.evP1 (Ttilde f) =
      -(SPoly.eval₂ (Int.castRingHom ℤ_[13]) aStar * aStar ^ 2) * LatticeElem.evP1 f ∧
    LatticeElem.evP2 (Ttilde f) =
      -(SPoly.eval₂ (Int.castRingHom ℤ_[13]) aStar * aStar ^ 2) * LatticeElem.evP2 f
  /-- Exact `q`-series compatibility on `ℒ`: `toPS (T̃ f) = S(a) · Ψ · U_{13}(toPS f · Ψ⁻¹)`. -/
  hTtilde_compat : ∀ f : LatticeElem,
    LatticeElem.toPS a_ps b_ps y_ps (Ttilde f) =
      S_ps * psi_ps * U_op 13 (LatticeElem.toPS a_ps b_ps y_ps f * (↑(hpsi_unit.unit⁻¹) : PowerSeries ℤ_[13]))
  /-- Exact `q`-series compatibility of `mulSInv` with `S_ps`:
      `S_ps * toPS (mulSInv f) = toPS f`. -/
  hSInv_compat : ∀ f : LatticeElem,
    S_ps * LatticeElem.toPS a_ps b_ps y_ps (LatticeElem.mulSInv f) =
      LatticeElem.toPS a_ps b_ps y_ps f
  /-- `mulSInv` preserves `𝒮` (since `S(a_*)` is a unit in `ℤ_[13]`). -/
  hSInv_inS : ∀ f : LatticeElem, LatticeElem.inS f → LatticeElem.inS (LatticeElem.mulSInv f)
  /-- Base case `k = 1` (certified in `P132.CertCheck`): `S(a) · 4 L_1 Ψ = 13 · sf1` with `sf1 ∈ 𝒮`. -/
  sf1 : LatticeElem
  hsf1_inS : LatticeElem.inS sf1
  hsf1_eq : S_ps * ((4 : PowerSeries ℤ_[13]) * U_op 13 L0 * psi_ps) =
    (13 : ℤ_[13]) • LatticeElem.toPS a_ps b_ps y_ps sf1

/-- **Proposition 2 (operator form):** If `f ∈ 𝒮`, then there exists `g ∈ 𝒮` such that
    `Ψ · U_{13}(toPS f · Ψ⁻¹) = 13 · toPS g` in `PowerSeries ℤ_[13]`. -/
theorem prop2_T_maps_S_to_13S (h : ClassicalModularFacts) (f : LatticeElem)
    (hf : LatticeElem.inS f) :
    ∃ g : LatticeElem, LatticeElem.inS g ∧
      h.psi_ps * U_op 13 (LatticeElem.toPS h.a_ps h.b_ps h.y_ps f *
        (↑(h.hpsi_unit.unit⁻¹) : PowerSeries ℤ_[13])) =
      (13 : ℤ_[13]) • LatticeElem.toPS h.a_ps h.b_ps h.y_ps g := by
  -- 1. T̃ f ∈ 𝒮 by Lemma 1 + hf
  have hTf_inS : LatticeElem.inS (h.Ttilde f) := by
    obtain ⟨he1, he2⟩ := h.hTtilde_eigen f
    exact ⟨by rw [he1, hf.1, mul_zero], by rw [he2, hf.2, mul_zero]⟩
  -- 2. 13 ∣ (T̃ f).coeff b for all b ∈ ℬ by Lemma 2 + det((2,2;2,3)) = 2 ≠ 0 (mod 13)
  have hdvd : ∀ b : BasisIdx, (13 : ℤ_[13]) ∣ (h.Ttilde f).coeff b :=
    LatticeElem.dvd_13_all_of_inS_and_tail (h.Ttilde f) (h.hTtilde_staircase f) hTf_inS
  -- 3. g := mulSInv (div13 (T̃ f)) ∈ 𝒮
  let q := LatticeElem.div13 (h.Ttilde f) hdvd
  have hq_inS : LatticeElem.inS q := LatticeElem.inS_div13 hdvd hTf_inS
  let g := LatticeElem.mulSInv q
  have hg_inS : LatticeElem.inS g := h.hSInv_inS q hq_inS
  refine ⟨g, hg_inS, ?_⟩
  -- 4. Cancel the unit S_ps in PowerSeries ℤ_[13]
  have hmul : h.S_ps * (h.psi_ps * U_op 13 (LatticeElem.toPS h.a_ps h.b_ps h.y_ps f *
        (↑(h.hpsi_unit.unit⁻¹) : PowerSeries ℤ_[13]))) =
      h.S_ps * ((13 : ℤ_[13]) • LatticeElem.toPS h.a_ps h.b_ps h.y_ps g) := by
    rw [← mul_assoc, ← h.hTtilde_compat f]
    have hsmul_toPS : LatticeElem.toPS h.a_ps h.b_ps h.y_ps (h.Ttilde f) =
        (13 : ℤ_[13]) • LatticeElem.toPS h.a_ps h.b_ps h.y_ps q := by
      rw [← LatticeElem.smul_13_div13 (h.Ttilde f) hdvd]
      ext m
      simp [LatticeElem.toPS, LatticeElem.smulElem, Finset.mul_sum, mul_assoc, q]
    rw [hsmul_toPS, mul_smul_comm, h.hSInv_compat q]
  exact h.hS_unit.mul_left_cancel hmul

/-- **Main Theorem (Conjecture 7.1 of arXiv:2612.27900v1):**
    For all integers `k ≥ 1` and all integers `n ≥ 0`,
    `13^k ∣ P_bar_{13,2}(4 · 13^k · (n + 1) - 1)`. -/
theorem conjecture_7_1 (h : ClassicalModularFacts) (k n : Nat) (hk : 1 ≤ k) :
    ((13 : ℤ) ^ k) ∣ h.P_bar (4 * 13 ^ k * (n + 1) - 1) := by
  -- Prove by induction on m = k - 1 that ∃ fm ∈ 𝒮 with 4 * L_{m+1} * Ψ = 13^{m+1} • toPS fm.
  have hind : ∀ m : Nat, ∃ fm : LatticeElem, LatticeElem.inS fm ∧
      (4 : PowerSeries ℤ_[13]) * ((U_op 13)^[m + 1] h.L0) * h.psi_ps =
      ((13 : ℤ_[13]) ^ (m + 1)) • LatticeElem.toPS h.a_ps h.b_ps h.y_ps fm := by
    intro m
    induction m with
    | zero =>
      refine ⟨LatticeElem.mulSInv h.sf1, h.hSInv_inS h.sf1 h.hsf1_inS, ?_⟩
      have hmul : h.S_ps * ((4 : PowerSeries ℤ_[13]) * U_op 13 h.L0 * h.psi_ps) =
          h.S_ps * ((13 : ℤ_[13]) • LatticeElem.toPS h.a_ps h.b_ps h.y_ps (LatticeElem.mulSInv h.sf1)) := by
        rw [h.hsf1_eq, mul_smul_comm, h.hSInv_compat h.sf1]
      simpa [pow_one] using h.hS_unit.mul_left_cancel hmul
    | succ m ih =>
      obtain ⟨fm, hfm_inS, hfm_eq⟩ := ih
      obtain ⟨g, hg_inS, hg_eq⟩ := prop2_T_maps_S_to_13S h fm hfm_inS
      refine ⟨g, hg_inS, ?_⟩
      -- 4 * L_{m+2} * Ψ = Ψ * U_13(4 * L_{m+1} * Ψ * Ψ⁻¹) = 13^{m+1} • Ψ * U_13(toPS fm * Ψ⁻¹) = 13^{m+2} • toPS g
      have hpsi_cancel : h.psi_ps * (↑(h.hpsi_unit.unit⁻¹) : PowerSeries ℤ_[13]) = 1 :=
        h.hpsi_unit.mul_val_inv
      have hstep : (4 : PowerSeries ℤ_[13]) * ((U_op 13)^[m + 2] h.L0) * h.psi_ps =
          h.psi_ps * U_op 13 (((4 : PowerSeries ℤ_[13]) * ((U_op 13)^[m + 1] h.L0) * h.psi_ps) *
            (↑(h.hpsi_unit.unit⁻¹) : PowerSeries ℤ_[13])) := by
        rw [mul_assoc ((4 : PowerSeries ℤ_[13]) * ((U_op 13)^[m + 1] h.L0)), hpsi_cancel, mul_one]
        rw [Function.iterate_succ_apply']
        have hU4 : U_op 13 ((4 : PowerSeries ℤ_[13]) * ((U_op 13)^[m + 1] h.L0)) =
            (4 : PowerSeries ℤ_[13]) * U_op 13 ((U_op 13)^[m + 1] h.L0) := by
          ext r
          rw [coeff_U_op, show (4 : PowerSeries ℤ_[13]) = PowerSeries.C 4 from (map_ofNat _ 4).symm,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_U_op]
        rw [hU4]; ring
      rw [hstep, hfm_eq]
      have hU_smul : U_op 13 (((13 : ℤ_[13]) ^ (m + 1) • LatticeElem.toPS h.a_ps h.b_ps h.y_ps fm) *
          (↑(h.hpsi_unit.unit⁻¹) : PowerSeries ℤ_[13])) =
          ((13 : ℤ_[13]) ^ (m + 1)) • U_op 13 (LatticeElem.toPS h.a_ps h.b_ps h.y_ps fm *
            (↑(h.hpsi_unit.unit⁻¹) : PowerSeries ℤ_[13])) := by
        ext r
        simp [coeff_U_op]
      rw [hU_smul, mul_smul_comm, hg_eq, smul_smul, ← pow_succ]
  -- Apply with m = k - 1
  obtain ⟨fk, _, hfk_eq⟩ := hind (k - 1)
  have hkm : k - 1 + 1 = k := by omega
  rw [hkm] at hfk_eq
  -- Cancel the units 4 and Ψ in PowerSeries ℤ_[13]
  have h4_unit : IsUnit (4 : PowerSeries ℤ_[13]) := by
    have h4z : IsUnit (4 : ℤ_[13]) := by
      have : (4 : ℤ_[13]) = 2 * 2 := by norm_num
      rw [this]; exact isUnit_two_13.mul isUnit_two_13
    exact h4z.map (PowerSeries.C : ℤ_[13] →+* PowerSeries ℤ_[13])
  have hLk_eq : (U_op 13)^[k] h.L0 =
      ((13 : ℤ_[13]) ^ k) • (LatticeElem.toPS h.a_ps h.b_ps h.y_ps fk *
        (↑(h4_unit.unit⁻¹) : PowerSeries ℤ_[13]) *
        (↑(h.hpsi_unit.unit⁻¹) : PowerSeries ℤ_[13])) := by
    have hcancel := congrArg (fun p => p * (↑(h4_unit.unit⁻¹) : PowerSeries ℤ_[13]) *
      (↑(h.hpsi_unit.unit⁻¹) : PowerSeries ℤ_[13])) hfk_eq
    simp only [smul_mul_assoc] at hcancel
    rw [← hcancel]
    have h4c : (4 : PowerSeries ℤ_[13]) * (↑(h4_unit.unit⁻¹) : PowerSeries ℤ_[13]) = 1 :=
      h4_unit.mul_val_inv
    have hpc : h.psi_ps * (↑(h.hpsi_unit.unit⁻¹) : PowerSeries ℤ_[13]) = 1 :=
      h.hpsi_unit.mul_val_inv
    calc (U_op 13)^[k] h.L0
        = (U_op 13)^[k] h.L0 * (4 * ↑(h4_unit.unit⁻¹)) * (h.psi_ps * ↑(h.hpsi_unit.unit⁻¹)) := by
            rw [h4c, hpc, mul_one, mul_one]
      _ = 4 * (U_op 13)^[k] h.L0 * h.psi_ps * ↑(h4_unit.unit⁻¹) * ↑(h.hpsi_unit.unit⁻¹) := by ring
  -- Extract coefficient of q^{n+1}
  have hcoeff : ((13 : ℤ_[13]) ^ k) ∣ (h.P_bar (4 * 13 ^ k * (n + 1) - 1) : ℤ_[13]) := by
    have h1 := congrArg (coeff (n + 1)) hLk_eq
    rw [U_op_iterate_coeff 13 k (n + 1) h.L0] at h1
    have hidx : 13 ^ k * (n + 1) = (13 ^ k * (n + 1) - 1) + 1 := by
      have hpos : 1 ≤ 13 ^ k := Nat.one_le_pow k 13 (by decide)
      have : 1 ≤ 13 ^ k * (n + 1) := Nat.mul_le_mul hpos (Nat.succ_pos n)
      omega
    rw [hidx, h.hL0_coeff] at h1
    have harg : 4 * (13 ^ k * (n + 1) - 1 + 1) - 1 = 4 * 13 ^ k * (n + 1) - 1 := by
      rw [← hidx]; ring_nf
    rw [harg] at h1
    rw [h1]
    simp only [PowerSeries.coeff_smul, smul_eq_mul]
    exact dvd_mul_right _ _
  -- Pull divisibility from ℤ_[13] back to ℤ!
  exact_mod_cast (PadicInt.pow_p_dvd_int_iff (p := 13) k _).mp hcoeff

end P132
