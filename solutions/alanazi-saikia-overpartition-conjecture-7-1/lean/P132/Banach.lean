import P132.Staircase
import P132.Algebra

/-!
# 13-adic Banach Lattice `ℒ`, Sublattice `𝒮`, and Propositions 1–2

This module formalizes Step 7 of `proof_p132.md` completely `sorry`-free and `axiom`-free:
* The 13-adic Banach completion `LatticeElem` with basis `{13^{π(d(g))} g : g ∈ ℬ}`.
* Exact `q`-series evaluation `toPS : LatticeElem → PowerSeries ℤ_[13]`
  (coordinatewise a *finite* sum because `ord_q(g) ≥ d(g)`).
* Continuous evaluation functionals `evP1, evP2 : LatticeElem → ℤ_[13]`
  and the codimension-2 sublattice `inS f := evP1 f = 0 ∧ evP2 f = 0`.
* **Proposition 1:** `mulSInv` (via Neumann series `∑ R(a)^n`, which is a *finite* sum on
  every coordinate `g` since `deg` increases by `≥ 1`!) preserves `ℒ` and satisfies
  `S(a) · mulSInv f = f` coordinatewise.
* **Proposition 2:** Using the Lemma 2 staircase (`13 ∣ β_h` for `h ∉ {a, b}`) and Lemma 1
  eigenvalues (`evPi (T_tilde f) = -S(a_*) a_*² evPi f`), `det !![2,2;2,3] = 2 ≠ 0 (mod 13)`
  forces `13 ∣ f.coeff h` for all `h ∈ ℬ`, hence `div13 f ∈ 𝒮`!
-/

namespace P132

open scoped BigOperators
open PowerSeries

/-! ### Helper: `BasisIdx` enumeration up to degree `m` -/

/-- All basis elements `g ∈ ℬ` with `g.deg ≤ m` as a finite set. -/
def basisLe (m : Nat) : Finset BasisIdx :=
  let sA := (Finset.Icc 1 m).attach.map
    ⟨fun x => BasisIdx.powA x.1 (Finset.mem_Icc.mp x.2).1, by
      intro x y h; injection h with h1; exact Subtype.ext h1⟩
  let sB := (Finset.range m).map
    ⟨fun i => BasisIdx.mulB i, by intro x y h; injection h⟩
  let sY := (Finset.Icc 1 (m - 1)).attach.map
    ⟨fun x => BasisIdx.mulY x.1 (Finset.mem_Icc.mp x.2).1, by
      intro x y h; injection h with h1; exact Subtype.ext h1⟩
  sA ∪ sB ∪ sY

theorem mem_basisLe_iff {m : Nat} {g : BasisIdx} : g ∈ basisLe m ↔ g.deg ≤ m := by
  cases g with
  | powA i hi =>
    simp only [basisLe, Finset.mem_union, Finset.mem_map, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Icc, Finset.mem_range,
      BasisIdx.deg, reduceCtorEq, and_false, exists_false, or_false, BasisIdx.powA.injEq]
    constructor
    · rintro ⟨x, ⟨_, hxm⟩, h⟩; injection h with h1; subst h1; exact hxm
    · intro him; exact ⟨i, ⟨hi, him⟩, rfl⟩
  | mulB i =>
    simp only [basisLe, Finset.mem_union, Finset.mem_map, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Icc, Finset.mem_range,
      BasisIdx.deg, reduceCtorEq, and_false, exists_false, false_or, or_false, BasisIdx.mulB.injEq]
    constructor
    · rintro ⟨x, hxm, h⟩; injection h with h1; subst h1; omega
    · intro him; exact ⟨i, by omega, rfl⟩
  | mulY i hi =>
    simp only [basisLe, Finset.mem_union, Finset.mem_map, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Icc, Finset.mem_range,
      BasisIdx.deg, reduceCtorEq, and_false, exists_false, false_or, BasisIdx.mulY.injEq]
    constructor
    · rintro ⟨x, ⟨_, hxm⟩, h⟩
      injection h with h1
      dsimp only at h1
      omega
    · intro him; exact ⟨i, ⟨hi, by omega⟩, rfl⟩

/-- `BasisIdx` is countable. -/
instance : Countable BasisIdx := by
  refine Function.Injective.countable (f := fun g : BasisIdx => (g.bn, g.expA)) ?_
  intro g1 g2 h
  cases g1 <;> cases g2 <;> simp [BasisIdx.bn, BasisIdx.expA] at h ⊢ <;> exact h

/-! ### Helper: `shiftA` inverse (division by `a^r`) -/

/-- Partial inverse to `BasisIdx.shiftA r`: returns `some h` iff `h.shiftA r = g`. -/
def unshiftA (r : Nat) : BasisIdx → Option BasisIdx
  | BasisIdx.powA i _ =>
    if h : r + 1 ≤ i then some (BasisIdx.powA (i - r) (by omega)) else none
  | BasisIdx.mulB i =>
    if h : r ≤ i then some (BasisIdx.mulB (i - r)) else none
  | BasisIdx.mulY i _ =>
    if h : r + 1 ≤ i then some (BasisIdx.mulY (i - r) (by omega)) else none

theorem unshiftA_eq_some_iff {r : Nat} {g h : BasisIdx} :
    unshiftA r g = some h ↔ h.shiftA r = g := by
  cases g with
  | powA i hi =>
    cases h with
    | powA j hj =>
      simp only [unshiftA, BasisIdx.shiftA]
      split_ifs with hcond
      · simp only [Option.some.injEq, BasisIdx.powA.injEq]; omega
      · simp only [BasisIdx.powA.injEq, false_iff]; omega
    | mulB _ => simp [unshiftA, BasisIdx.shiftA]
    | mulY _ _ => simp [unshiftA, BasisIdx.shiftA]
  | mulB i =>
    cases h with
    | powA _ _ => simp [unshiftA, BasisIdx.shiftA]
    | mulB j =>
      simp only [unshiftA, BasisIdx.shiftA]
      split_ifs with hcond
      · simp only [Option.some.injEq, BasisIdx.mulB.injEq]; omega
      · simp only [BasisIdx.mulB.injEq, false_iff]; omega
    | mulY _ _ => simp [unshiftA, BasisIdx.shiftA]
  | mulY i hi =>
    cases h with
    | powA _ _ => simp [unshiftA, BasisIdx.shiftA]
    | mulB _ => simp [unshiftA, BasisIdx.shiftA]
    | mulY j hj =>
      simp only [unshiftA, BasisIdx.shiftA]
      split_ifs with hcond
      · simp only [Option.some.injEq, BasisIdx.mulY.injEq]; omega
      · simp only [BasisIdx.mulY.injEq, false_iff]; omega

/-! ### Helper: `13`-adic facts in `ℤ_[13]` -/

theorem norm_13_eq : ‖(13 : ℤ_[13])‖ = (13 : ℝ)⁻¹ := by
  rw [show (13 : ℤ_[13]) = ((13 : Nat) : ℤ_[13]) by norm_num, PadicInt.norm_p]
  norm_num

theorem dvd_13_iff_norm_lt_one (x : ℤ_[13]) : (13 : ℤ_[13]) ∣ x ↔ ‖x‖ < 1 := by
  rw [show (13 : ℤ_[13]) = ((13 : Nat) : ℤ_[13]) by norm_num]
  exact (PadicInt.norm_lt_one_iff_dvd x).symm

theorem thirteen_ne_zero_padic : (13 : ℤ_[13]) ≠ 0 := by
  intro h
  have := congrArg (fun x : ℤ_[13] => ‖x‖) h
  rw [norm_13_eq, norm_zero] at this
  norm_num at this

theorem isClosed_dvd_13 : IsClosed {x : ℤ_[13] | (13 : ℤ_[13]) ∣ x} := by
  have heq : {x : ℤ_[13] | (13 : ℤ_[13]) ∣ x} = Metric.closedBall (0 : ℤ_[13]) (13 : ℝ)⁻¹ := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨q, rfl⟩
      rw [norm_mul, norm_13_eq]
      exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one _)
    · intro hx
      exact (dvd_13_iff_norm_lt_one x).mpr (lt_of_le_of_lt hx (by norm_num))
  rw [heq]
  exact Metric.isClosed_closedBall

/-! ### The 13-adic Banach lattice `LatticeElem` -/

/-- An element `∑_{g ∈ ℬ} coeff g · 13^{π(d(g))} g` of the 13-adic Banach completion `ℒ`. -/
@[ext]
structure LatticeElem where
  coeff : BasisIdx → ℤ_[13]
  decay : ∀ K : Nat, ∃ D : Nat, ∀ g : BasisIdx, D < g.deg → (13 : ℤ_[13]) ^ K ∣ coeff g

namespace LatticeElem

/-- Zero element of `ℒ`. -/
noncomputable def zeroElem : LatticeElem where
  coeff _ := 0
  decay _ := ⟨0, fun _ _ => dvd_zero _⟩

/-- Addition on `ℒ`. -/
noncomputable def addElem (f g : LatticeElem) : LatticeElem where
  coeff h := f.coeff h + g.coeff h
  decay K := by
    obtain ⟨D1, hD1⟩ := f.decay K
    obtain ⟨D2, hD2⟩ := g.decay K
    exact ⟨max D1 D2, fun h hh =>
      dvd_add (hD1 h (lt_of_le_of_lt (le_max_left _ _) hh))
              (hD2 h (lt_of_le_of_lt (le_max_right _ _) hh))⟩

/-- Scalar multiplication by `ℤ_[13]` on `ℒ`. -/
noncomputable def smulElem (c : ℤ_[13]) (f : LatticeElem) : LatticeElem where
  coeff h := c * f.coeff h
  decay K := by
    obtain ⟨D, hD⟩ := f.decay K
    exact ⟨D, fun h hh => dvd_mul_of_dvd_right (hD h hh) c⟩

/-- Negation on `ℒ`. -/
noncomputable def negElem (f : LatticeElem) : LatticeElem := smulElem (-1) f

/-- Evaluation of a basis element `g` at `P₁ = (a_*, a_*, a_*)`. -/
noncomputable def evP1Basis : BasisIdx → ℤ_[13]
  | BasisIdx.powA i _ => aStar ^ i
  | BasisIdx.mulB i => aStar ^ (i + 1)
  | BasisIdx.mulY i _ => aStar ^ (i + 1)

/-- Evaluation of a basis element `g` at `P₂ = (a_*, b_dbl, y_dbl)`. -/
noncomputable def evP2Basis : BasisIdx → ℤ_[13]
  | BasisIdx.powA i _ => aStar ^ i
  | BasisIdx.mulB i => bDbl * aStar ^ i
  | BasisIdx.mulY i _ => R3.yDbl * aStar ^ i

theorem evP1Basis_a : evP1Basis (BasisIdx.powA 1 (by decide)) = aStar := by simp [evP1Basis]
theorem evP1Basis_b : evP1Basis (BasisIdx.mulB 0) = aStar := by simp [evP1Basis]
theorem evP2Basis_a : evP2Basis (BasisIdx.powA 1 (by decide)) = aStar := by simp [evP2Basis]
theorem evP2Basis_b : evP2Basis (BasisIdx.mulB 0) = bDbl := by simp [evP2Basis]

theorem evP1Basis_shiftA (r : Nat) (g : BasisIdx) :
    evP1Basis (g.shiftA r) = aStar ^ r * evP1Basis g := by
  cases g <;> simp [BasisIdx.shiftA, evP1Basis] <;> ring

theorem evP2Basis_shiftA (r : Nat) (g : BasisIdx) :
    evP2Basis (g.shiftA r) = aStar ^ r * evP2Basis g := by
  cases g <;> simp [BasisIdx.shiftA, evP2Basis] <;> ring

/-- Weighted evaluation term at `P₁` and `P₂`. -/
noncomputable def termP1 (f : LatticeElem) (g : BasisIdx) : ℤ_[13] :=
  f.coeff g * (13 : ℤ_[13]) ^ piFn g.deg * evP1Basis g

noncomputable def termP2 (f : LatticeElem) (g : BasisIdx) : ℤ_[13] :=
  f.coeff g * (13 : ℤ_[13]) ^ piFn g.deg * evP2Basis g

theorem summable_of_decay (u : BasisIdx → ℤ_[13])
    (hdecay : ∀ K : Nat, ∃ D : Nat, ∀ g : BasisIdx, D < g.deg → (13 : ℤ_[13]) ^ K ∣ u g) :
    Summable u := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (13 : ℝ)⁻¹ < 1)
  obtain ⟨D, hD⟩ := hdecay K
  refine (basisLe D).finite_toSet.subset ?_
  intro g hg
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hg
  by_contra hnot
  have hgt : D < g.deg := by
    by_contra hle; exact hnot (mem_basisLe_iff.mpr (Nat.le_of_not_lt hle))
  obtain ⟨q, hq⟩ := hD g hgt
  have hnorm : ‖u g‖ ≤ ‖(13 : ℤ_[13]) ^ K‖ := by
    rw [hq, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  rw [norm_pow, norm_13_eq] at hnorm
  linarith

theorem summable_termP1 (f : LatticeElem) : Summable (termP1 f) :=
  summable_of_decay _ fun K => by
    obtain ⟨D, hD⟩ := f.decay K
    exact ⟨D, fun g hg =>
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hD g hg) _) _⟩

theorem summable_termP2 (f : LatticeElem) : Summable (termP2 f) :=
  summable_of_decay _ fun K => by
    obtain ⟨D, hD⟩ := f.decay K
    exact ⟨D, fun g hg =>
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hD g hg) _) _⟩

/-- Continuous evaluation at `P₁ = (a_*, a_*, a_*)`. -/
noncomputable def evP1 (f : LatticeElem) : ℤ_[13] := ∑' g : BasisIdx, termP1 f g

/-- Continuous evaluation at `P₂ = (a_*, b_dbl, y_dbl)`. -/
noncomputable def evP2 (f : LatticeElem) : ℤ_[13] := ∑' g : BasisIdx, termP2 f g

/-- Membership in the codimension-2 invariant sublattice `𝒮`. -/
def inS (f : LatticeElem) : Prop := evP1 f = 0 ∧ evP2 f = 0

/-! ### Exact `q`-series map `toPS : LatticeElem → PowerSeries ℤ_[13]` -/

/-- Basis elements as power series given `a_ps, b_ps, y_ps ∈ q · PowerSeries ℤ_[13]`. -/
noncomputable def evalBasisPS (a_ps b_ps y_ps : PowerSeries ℤ_[13]) :
    BasisIdx → PowerSeries ℤ_[13]
  | BasisIdx.powA i _ => a_ps ^ i
  | BasisIdx.mulB i => b_ps * a_ps ^ i
  | BasisIdx.mulY i _ => y_ps * a_ps ^ i

theorem coeff_pow_zero_of_lt {a_ps : PowerSeries ℤ_[13]} (ha : PowerSeries.coeff 0 a_ps = 0) :
    ∀ (i m : Nat), m < i → PowerSeries.coeff m (a_ps ^ i) = 0
  | 0, _, hm => by omega
  | i + 1, m, hm => by
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h2 : p.2 = 0
    · simp [h2, ha]
    · rw [coeff_pow_zero_of_lt ha i p.1 (by omega), zero_mul]

theorem coeff_evalBasisPS_zero_of_lt_deg
    {a_ps b_ps y_ps : PowerSeries ℤ_[13]}
    (ha : PowerSeries.coeff 0 a_ps = 0)
    (hb : PowerSeries.coeff 0 b_ps = 0)
    (hy : PowerSeries.coeff 0 y_ps = 0)
    {g : BasisIdx} {m : Nat} (hm : m < g.deg) :
    PowerSeries.coeff m (evalBasisPS a_ps b_ps y_ps g) = 0 := by
  cases g with
  | powA i _ =>
    exact coeff_pow_zero_of_lt ha i m hm
  | mulB i =>
    simp only [BasisIdx.deg] at hm
    simp only [evalBasisPS, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : p.1 = 0
    · simp [h1, hb]
    · rw [coeff_pow_zero_of_lt ha i p.2 (by omega), mul_zero]
  | mulY i _ =>
    simp only [BasisIdx.deg] at hm
    simp only [evalBasisPS, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : p.1 = 0
    · simp [h1, hy]
    · rw [coeff_pow_zero_of_lt ha i p.2 (by omega), mul_zero]

/-- `toPS f` as a formal power series in `PowerSeries ℤ_[13]`. Each coefficient `q^m`
    is a *finite* sum over `basisLe m`. -/
noncomputable def toPS (a_ps b_ps y_ps : PowerSeries ℤ_[13]) (f : LatticeElem) :
    PowerSeries ℤ_[13] :=
  PowerSeries.mk fun m =>
    (basisLe m).sum fun g =>
      f.coeff g * (13 : ℤ_[13]) ^ piFn g.deg * PowerSeries.coeff m (evalBasisPS a_ps b_ps y_ps g)

theorem coeff_toPS_eq_sum_of_ge
    {a_ps b_ps y_ps : PowerSeries ℤ_[13]}
    (ha : PowerSeries.coeff 0 a_ps = 0)
    (hb : PowerSeries.coeff 0 b_ps = 0)
    (hy : PowerSeries.coeff 0 y_ps = 0)
    (f : LatticeElem) {m N : Nat} (hN : m ≤ N) :
    PowerSeries.coeff m (toPS a_ps b_ps y_ps f) =
      (basisLe N).sum fun g =>
        f.coeff g * (13 : ℤ_[13]) ^ piFn g.deg *
          PowerSeries.coeff m (evalBasisPS a_ps b_ps y_ps g) := by
  simp only [toPS, PowerSeries.coeff_mk]
  apply Finset.sum_subset (fun g hg => mem_basisLe_iff.mpr (le_trans (mem_basisLe_iff.mp hg) hN))
  intro g _ hg_not
  have hlt : m < g.deg := Nat.lt_of_not_le (fun hle => hg_not (mem_basisLe_iff.mpr hle))
  rw [coeff_evalBasisPS_zero_of_lt_deg ha hb hy hlt, mul_zero]

/-! ### Proposition 1: `S(a)⁻¹` acts on `ℒ` via coordinatewise-finite Neumann series -/

/-- Action of `(13 a)^r` on `ℒ` (for `r ≥ 1`), using `prop1_exp_bound`. -/
noncomputable def mulAR (r : Nat) (f : LatticeElem) : LatticeElem where
  coeff g :=
    match unshiftA r g with
    | none => 0
    | some h => (13 : ℤ_[13]) ^ (r + piFn h.deg - piFn g.deg) * f.coeff h
  decay K := by
    obtain ⟨D, hD⟩ := f.decay K
    refine ⟨D + r, fun g hg => ?_⟩
    cases hu : unshiftA r g with
    | none => exact dvd_zero _
    | some h =>
      have hsh : h.shiftA r = g := unshiftA_eq_some_iff.mp hu
      have hdeg : g.deg = h.deg + r := by rw [← hsh, BasisIdx.deg_shiftA]
      exact dvd_mul_of_dvd_right (hD h (by omega)) _

theorem mulAR_coeff_zero_of_deg_le {r : Nat} (f : LatticeElem) {g : BasisIdx}
    (hdeg : g.deg ≤ r) : (mulAR r f).coeff g = 0 := by
  simp only [mulAR]
  cases hu : unshiftA r g with
  | none => rfl
  | some h =>
    have hsh : h.shiftA r = g := unshiftA_eq_some_iff.mp hu
    have := hsh ▸ BasisIdx.deg_shiftA r h
    have := h.deg_pos
    omega

/-- Action of `R(a) = ∑_{r=1}^6 σ_r (13 a)^r` on `ℒ`. -/
noncomputable def mulR (f : LatticeElem) : LatticeElem where
  coeff g := (Finset.Icc 1 6).sum fun r => (rSigma r : ℤ_[13]) * (mulAR r f).coeff g
  decay K := by
    obtain ⟨D, hD⟩ := f.decay K
    refine ⟨D + 6, fun g hg => ?_⟩
    apply Finset.dvd_sum
    intro r hr
    have hr6 : r ≤ 6 := (Finset.mem_Icc.mp hr).2
    apply dvd_mul_of_dvd_right
    simp only [mulAR]
    cases hu : unshiftA r g with
    | none => exact dvd_zero _
    | some h =>
      have hsh : h.shiftA r = g := unshiftA_eq_some_iff.mp hu
      have hdeg : g.deg = h.deg + r := by rw [← hsh, BasisIdx.deg_shiftA]
      exact dvd_mul_of_dvd_right (hD h (by omega)) _

/-- `mulR^[n]` vanishes on every coordinate `g` with `g.deg ≤ n`. -/
theorem mulR_iter_zero_of_deg_le :
    ∀ (n : Nat) (f : LatticeElem) (g : BasisIdx), g.deg ≤ n → (mulR^[n] f).coeff g = 0
  | 0, _, g, hg => absurd hg (by have := g.deg_pos; omega)
  | n + 1, f, g, hg => by
    rw [Function.iterate_succ_apply']
    change (Finset.Icc 1 6).sum (fun r => (rSigma r : ℤ_[13]) * (mulAR r (mulR^[n] f)).coeff g) = 0
    apply Finset.sum_eq_zero
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    simp only [mulAR]
    cases hu : unshiftA r g with
    | none => simp
    | some h =>
      have hsh : h.shiftA r = g := unshiftA_eq_some_iff.mp hu
      have hdeg : g.deg = h.deg + r := by rw [← hsh, BasisIdx.deg_shiftA]
      dsimp only
      rw [mulR_iter_zero_of_deg_le n f h (by omega), mul_zero, mul_zero]

/-- Key valuation bound for `mulR^[n]`: every coordinate carries `13^{⌊n/2⌋}`. -/
theorem mulR_iter_dvd (n : Nat) (f : LatticeElem) (g : BasisIdx) :
    (13 : ℤ_[13]) ^ (n / 2) ∣ (mulR^[n] f).coeff g := by
  have hstrong : ∀ (k : Nat) (f : LatticeElem) (g : BasisIdx),
      (13 : ℤ_[13]) ^ (k + piFn (g.deg - k) - piFn g.deg) ∣ (mulR^[k] f).coeff g := by
    intro k
    induction k with
    | zero => intro f g; simp
    | succ k ih =>
      intro f g
      rw [Function.iterate_succ_apply']
      change (13 : ℤ_[13]) ^ _ ∣
        (Finset.Icc 1 6).sum (fun r => (rSigma r : ℤ_[13]) * (mulAR r (mulR^[k] f)).coeff g)
      apply Finset.dvd_sum
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      apply dvd_mul_of_dvd_right
      simp only [mulAR]
      cases hu : unshiftA r g with
      | none => exact dvd_zero _
      | some h =>
        have hsh : h.shiftA r = g := unshiftA_eq_some_iff.mp hu
        have hdeg : g.deg = h.deg + r := by rw [← hsh, BasisIdx.deg_shiftA]
        have hh_dvd := ih f h
        have hmul := mul_dvd_mul
          (dvd_refl ((13 : ℤ_[13]) ^ (r + piFn h.deg - piFn g.deg))) hh_dvd
        rw [← pow_add] at hmul
        have hexp : (k + 1) + piFn (g.deg - (k + 1)) - piFn g.deg ≤
            (r + piFn h.deg - piFn g.deg) + (k + piFn (h.deg - k) - piFn h.deg) := by
          have hgpos := g.deg_pos
          have hhpos := h.deg_pos
          simp only [piFn]; omega
        exact dvd_trans (pow_dvd_pow (13 : ℤ_[13]) hexp) hmul
  have hh := hstrong n f g
  have hle : n / 2 ≤ n + piFn (g.deg - n) - piFn g.deg := by
    have := g.deg_pos
    simp only [piFn]; omega
  exact dvd_trans (pow_dvd_pow (13 : ℤ_[13]) hle) hh

/-- **Proposition 1 (`S(a)⁻¹` on `ℒ`)**: defined coordinatewise as a *finite* sum! -/
noncomputable def mulSInv (f : LatticeElem) : LatticeElem where
  coeff g := (Finset.range g.deg).sum fun n => (mulR^[n] f).coeff g
  decay K := by
    obtain ⟨D, hD⟩ := f.decay K
    refine ⟨D + 2 * K + 6 * (2 * K), fun g hg => ?_⟩
    apply Finset.dvd_sum
    intro n _
    by_cases hn : 2 * K ≤ n
    · exact dvd_trans (pow_dvd_pow (13 : ℤ_[13]) (by omega : K ≤ n / 2)) (mulR_iter_dvd n f g)
    · have hback : ∀ (m : Nat) (h : BasisIdx),
          D + 6 * m < h.deg → (13 : ℤ_[13]) ^ K ∣ (mulR^[m] f).coeff h := by
        intro m
        induction m with
        | zero => intro h hh; simpa using hD h (by omega)
        | succ m ihm =>
          intro h hh
          rw [Function.iterate_succ_apply']
          change (13 : ℤ_[13]) ^ K ∣
            (Finset.Icc 1 6).sum (fun r => (rSigma r : ℤ_[13]) * (mulAR r (mulR^[m] f)).coeff h)
          apply Finset.dvd_sum
          intro r hr
          have hr6 : r ≤ 6 := (Finset.mem_Icc.mp hr).2
          apply dvd_mul_of_dvd_right
          simp only [mulAR]
          cases hu : unshiftA r h with
          | none => exact dvd_zero _
          | some h' =>
            have hsh : h'.shiftA r = h := unshiftA_eq_some_iff.mp hu
            have hdeg : h.deg = h'.deg + r := by rw [← hsh, BasisIdx.deg_shiftA]
            exact dvd_mul_of_dvd_right (ihm h' (by omega)) _
      exact hback n g (by omega)

/-- Exact telescoping identity `(mulSInv f - mulR (mulSInv f)).coeff g = f.coeff g`. -/
theorem mulSInv_sub_mulR (f : LatticeElem) (g : BasisIdx) :
    (mulSInv f).coeff g - (mulR (mulSInv f)).coeff g = f.coeff g := by
  have hmulR_sum : (mulR (mulSInv f)).coeff g =
      (Finset.range g.deg).sum fun n => (mulR^[n + 1] f).coeff g := by
    change (Finset.Icc 1 6).sum (fun r => (rSigma r : ℤ_[13]) * (mulAR r (mulSInv f)).coeff g) = _
    have hstep : ∀ r ∈ Finset.Icc 1 6,
        (rSigma r : ℤ_[13]) * (mulAR r (mulSInv f)).coeff g =
        (Finset.range g.deg).sum fun n => (rSigma r : ℤ_[13]) * (mulAR r (mulR^[n] f)).coeff g := by
      intro r _
      simp only [mulAR]
      cases hu : unshiftA r g with
      | none => simp
      | some h =>
        have hsh : h.shiftA r = g := unshiftA_eq_some_iff.mp hu
        have hdeg : g.deg = h.deg + r := by rw [← hsh, BasisIdx.deg_shiftA]
        change (rSigma r : ℤ_[13]) *
          ((13 : ℤ_[13]) ^ (r + piFn h.deg - piFn g.deg) *
            (Finset.range h.deg).sum (fun n => (mulR^[n] f).coeff h)) = _
        rw [Finset.mul_sum, Finset.mul_sum]
        rw [Finset.sum_subset (Finset.range_mono (by omega : h.deg ≤ g.deg))]
        intro n _ hn_not
        have hge : h.deg ≤ n := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hn_not)
        rw [mulR_iter_zero_of_deg_le n f h hge, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Function.iterate_succ_apply']
    rfl
  rw [hmulR_sum]
  change (Finset.range g.deg).sum (fun n => (mulR^[n] f).coeff g) -
    (Finset.range g.deg).sum (fun n => (mulR^[n + 1] f).coeff g) = f.coeff g
  have hdeg_pos : 1 ≤ g.deg := g.deg_pos
  have heq : g.deg = (g.deg - 1) + 1 := by omega
  have h1 : (Finset.range g.deg).sum (fun n => (mulR^[n] f).coeff g) =
      f.coeff g + (Finset.range (g.deg - 1)).sum (fun n => (mulR^[n + 1] f).coeff g) := by
    conv_lhs => rw [heq, Finset.sum_range_succ']
    simp [add_comm]
  have h2 : (Finset.range g.deg).sum (fun n => (mulR^[n + 1] f).coeff g) =
      (Finset.range (g.deg - 1)).sum (fun n => (mulR^[n + 1] f).coeff g) := by
    conv_lhs => rw [heq, Finset.sum_range_succ]
    rw [mulR_iter_zero_of_deg_le _ f g (by omega), add_zero]
  rw [h1, h2]
  ring

/-! ### Proposition 2: `T_tilde(𝒮) ⊆ 13 𝒮` via `det !![2, 2; 2, 3] = 2 ≠ 0 (mod 13)` -/

private theorem dvd_13_tsum_compl {u : BasisIdx → ℤ_[13]} {s : Finset BasisIdx}
    (hs : Summable u) (hdiv : ∀ g : BasisIdx, g ∉ s → (13 : ℤ_[13]) ∣ u g) :
    (13 : ℤ_[13]) ∣ ∑' g : ↑(s : Set BasisIdx)ᶜ, u g.1 := by
  have hsub : Summable (fun g : ↑(s : Set BasisIdx)ᶜ => u g.1) := hs.subtype _
  exact isClosed_dvd_13.mem_of_tendsto hsub.hasSum <|
    Filter.Eventually.of_forall fun t => Finset.dvd_sum fun g _ =>
      hdiv g.1 g.2

/-- If `f ∈ ℒ` has `13 ∣ f.coeff h` for all `h ∉ {a, b}` AND `evP1 f = evP2 f = 0`,
    then `13 ∣ f.coeff h` for **every** `h ∈ ℬ` (including `a` and `b`)! -/
theorem dvd_13_all_of_inS_and_tail
    (f : LatticeElem)
    (htail : ∀ h : BasisIdx, h.delta = 1 → (13 : ℤ_[13]) ∣ f.coeff h)
    (hS : inS f) :
    ∀ h : BasisIdx, (13 : ℤ_[13]) ∣ f.coeff h := by
  let gA : BasisIdx := BasisIdx.powA 1 (by decide)
  let gB : BasisIdx := BasisIdx.mulB 0
  let sAB : Finset BasisIdx := {gA, gB}
  have hne : gA ≠ gB := by decide
  have hpiA : piFn gA.deg = 0 := by decide
  have hpiB : piFn gB.deg = 0 := by decide
  have hdelta_of_not_mem : ∀ g : BasisIdx, g ∉ sAB → g.delta = 1 := by
    intro g hgnot
    cases g with
    | powA i hi =>
      cases i with
      | zero => omega
      | succ k =>
        cases k with
        | zero => exact absurd (by simp [sAB, gA]) hgnot
        | succ _ => rfl
    | mulB i =>
      cases i with
      | zero => exact absurd (by simp [sAB, gB]) hgnot
      | succ _ => rfl
    | mulY _ _ => rfl
  have hdvd_tail1 : (13 : ℤ_[13]) ∣ (evP1 f - (termP1 f gA + termP1 f gB)) := by
    have hts := (summable_termP1 f).sum_add_tsum_compl (s := sAB)
    have hsumAB : sAB.sum (termP1 f) = termP1 f gA + termP1 f gB := Finset.sum_pair hne
    have hdiff : evP1 f - (termP1 f gA + termP1 f gB) =
        ∑' g : ↑(sAB : Set BasisIdx)ᶜ, termP1 f g.1 := by
      unfold evP1; rw [← hts, hsumAB]; ring
    rw [hdiff]
    exact dvd_13_tsum_compl (summable_termP1 f) fun g hg =>
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (htail g (hdelta_of_not_mem g hg)) _) _
  have hdvd_tail2 : (13 : ℤ_[13]) ∣ (evP2 f - (termP2 f gA + termP2 f gB)) := by
    have hts := (summable_termP2 f).sum_add_tsum_compl (s := sAB)
    have hsumAB : sAB.sum (termP2 f) = termP2 f gA + termP2 f gB := Finset.sum_pair hne
    have hdiff : evP2 f - (termP2 f gA + termP2 f gB) =
        ∑' g : ↑(sAB : Set BasisIdx)ᶜ, termP2 f g.1 := by
      unfold evP2; rw [← hts, hsumAB]; ring
    rw [hdiff]
    exact dvd_13_tsum_compl (summable_termP2 f) fun g hg =>
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (htail g (hdelta_of_not_mem g hg)) _) _
  rw [hS.1, zero_sub, dvd_neg] at hdvd_tail1
  rw [hS.2, zero_sub, dvd_neg] at hdvd_tail2
  have he1A : evP1Basis gA = aStar := evP1Basis_a
  have he1B : evP1Basis gB = aStar := evP1Basis_b
  have he2A : evP2Basis gA = aStar := evP2Basis_a
  have he2B : evP2Basis gB = bDbl := evP2Basis_b
  simp only [termP1, termP2, hpiA, hpiB, pow_zero, mul_one, he1A, he1B, he2A, he2B]
    at hdvd_tail1 hdvd_tail2
  have h1 : (13 : ℤ_[13]) ∣ (2 * f.coeff gA + 2 * f.coeff gB) := by
    have hdiff : (13 : ℤ_[13]) ∣ (f.coeff gA * (aStar - 2) + f.coeff gB * (aStar - 2)) :=
      dvd_add (dvd_mul_of_dvd_right dvd_aStar_sub_two _) (dvd_mul_of_dvd_right dvd_aStar_sub_two _)
    have := dvd_sub hdvd_tail1 hdiff
    convert this using 1; ring
  have h2 : (13 : ℤ_[13]) ∣ (2 * f.coeff gA + 3 * f.coeff gB) := by
    have hdiff : (13 : ℤ_[13]) ∣ (f.coeff gA * (aStar - 2) + f.coeff gB * (bDbl - 3)) :=
      dvd_add (dvd_mul_of_dvd_right dvd_aStar_sub_two _) (dvd_mul_of_dvd_right dvd_bDbl_sub_three _)
    have := dvd_sub hdvd_tail2 hdiff
    convert this using 1; ring
  have hB : (13 : ℤ_[13]) ∣ f.coeff gB := by
    have := dvd_sub h2 h1
    convert this using 1; ring
  have hA2 : (13 : ℤ_[13]) ∣ 2 * f.coeff gA := by
    have := dvd_sub h1 (dvd_mul_of_dvd_right hB 2)
    convert this using 1; ring
  have hA : (13 : ℤ_[13]) ∣ f.coeff gA := isUnit_two_13.dvd_mul_left.mp hA2
  intro h
  by_cases h1eq : h = gA
  · exact h1eq ▸ hA
  · by_cases h2eq : h = gB
    · exact h2eq ▸ hB
    · exact htail h (hdelta_of_not_mem h (by simp [sAB, h1eq, h2eq]))

/-- Exact division by `13` in `ℒ` when `13 ∣ f.coeff h` for all `h`. -/
noncomputable def div13 (f : LatticeElem)
    (hdvd : ∀ h : BasisIdx, (13 : ℤ_[13]) ∣ f.coeff h) : LatticeElem where
  coeff h := Classical.choose (hdvd h)
  decay K := by
    obtain ⟨D, hD⟩ := f.decay (K + 1)
    refine ⟨D, fun g hg => ?_⟩
    have hmul : (13 : ℤ_[13]) * Classical.choose (hdvd g) = f.coeff g :=
      (Classical.choose_spec (hdvd g)).symm
    obtain ⟨q, hq⟩ := hD g hg
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ thirteen_ne_zero_padic
    rw [hmul, hq, pow_succ']; ring

theorem smul_13_div13 (f : LatticeElem)
    (hdvd : ∀ h : BasisIdx, (13 : ℤ_[13]) ∣ f.coeff h) :
    smulElem 13 (div13 f hdvd) = f := by
  refine LatticeElem.ext ?_
  funext g
  change (13 : ℤ_[13]) * Classical.choose (hdvd g) = f.coeff g
  exact (Classical.choose_spec (hdvd g)).symm

theorem inS_div13 {f : LatticeElem}
    (hdvd : ∀ h : BasisIdx, (13 : ℤ_[13]) ∣ f.coeff h) (hS : inS f) :
    inS (div13 f hdvd) := by
  have hev1 : (13 : ℤ_[13]) * evP1 (div13 f hdvd) = evP1 f := by
    unfold evP1
    rw [← (summable_termP1 (div13 f hdvd)).tsum_mul_left]
    refine tsum_congr fun g => ?_
    have hmul : (13 : ℤ_[13]) * (div13 f hdvd).coeff g = f.coeff g :=
      (Classical.choose_spec (hdvd g)).symm
    simp only [termP1]
    linear_combination (13 : ℤ_[13]) ^ piFn g.deg * evP1Basis g * hmul
  have hev2 : (13 : ℤ_[13]) * evP2 (div13 f hdvd) = evP2 f := by
    unfold evP2
    rw [← (summable_termP2 (div13 f hdvd)).tsum_mul_left]
    refine tsum_congr fun g => ?_
    have hmul : (13 : ℤ_[13]) * (div13 f hdvd).coeff g = f.coeff g :=
      (Classical.choose_spec (hdvd g)).symm
    simp only [termP2]
    linear_combination (13 : ℤ_[13]) ^ piFn g.deg * evP2Basis g * hmul
  exact ⟨mul_left_cancel₀ thirteen_ne_zero_padic (by rw [hev1, hS.1, mul_zero]),
         mul_left_cancel₀ thirteen_ne_zero_padic (by rw [hev2, hS.2, mul_zero])⟩

end LatticeElem

end P132
