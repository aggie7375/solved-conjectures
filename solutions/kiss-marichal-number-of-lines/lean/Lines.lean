import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Kiss and Marichal, arXiv:2110.06807v2, §6, first question.
We refute the universal conjecture in dimension two. Lines are actual affine
spans over the reals. Integer incidence codes serve only to compute their count.
-/
namespace Lines
abbrev I := Fin 8
abbrev Z := ℤ × ℤ
def X (i : I) : Z :=
  if i.val < 4 then ((i.val : ℤ) + 1, 0) else (0, (i.val : ℤ) - 3)

def det {R : Type} [CommRing R] (a b p : R × R) : R :=
  (b.1-a.1)*(p.2-a.2) - (b.2-a.2)*(p.1-a.1)

def pairs (v : I → Z) : Finset (I × I) :=
  Finset.univ.filter fun ij => ij.1 < ij.2 ∧ v ij.1 ≠ v ij.2

/-- Each pair contributes the indices collinear with it. Image removes duplicates. -/
def codes (v : I → Z) :=
  (pairs v).image fun ij =>
    (Finset.univ : Finset I).filter fun k => det (v ij.1) (v ij.2) (v k) = 0

set_option maxHeartbeats 4000000
theorem start : (codes X).card = 18 := by decide +kernel
theorem changed (i : I) : (codes (Function.update X i (0,0))).card = 14 := by
  fin_cases i <;> decide +kernel

abbrev Plane := ℝ × ℝ
abbrev Flat := AffineSubspace ℝ Plane

open scoped Affine
open Classical in
noncomputable def determined {n : ℕ} (v : Fin n → Plane) : Finset Flat :=
  (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ v ij.1 ≠ v ij.2).image fun ij => line[ℝ, v ij.1, v ij.2]

noncomputable def d {n : ℕ} (v : Fin n → Plane) := (determined v).card

theorem incidence (a b p : Plane) (h : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ det a b p = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply_module', det]
    ring
  · intro e
    unfold det at e
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 := fun he =>
        h (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp he).symm)
      refine ⟨(p.2-a.2)/(b.2-a.2), ?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      · field_simp
        linear_combination e
      · field_simp; ring
    · refine ⟨(p.1-a.1)/(b.1-a.1), ?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      · field_simp; ring
      · field_simp
        linear_combination -e

noncomputable def liftZ (p : Z) : Plane := (p.1,p.2)

theorem lift_inj : Function.Injective liftZ := by
  intro a b h
  simpa [liftZ, Prod.ext_iff] using h

open Classical in
noncomputable def traceOn (v : I → Plane) (L : Flat) : Finset I :=
  Finset.univ.filter fun k => v k ∈ L

/-- Two determined lines with the same trace contain each other's generating
pairs, so they are equal. Thus counting traces counts real lines exactly. -/
theorem transfer (v : I → Z) : d (liftZ ∘ v) = (codes v).card := by
  classical
  let w := liftZ ∘ v
  have sub : ∀ L ∈ determined w, ∀ M : Flat, traceOn w L = traceOn w M → L ≤ M := by
    intro L hL M e
    unfold determined at hL
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hL
    have f : ∀ k, w k ∈ line[ℝ, w ij.1, w ij.2] → w k ∈ M := by
      intro k hk
      have ht : k ∈ traceOn w M := e ▸ (show k ∈ traceOn w (line[ℝ, w ij.1, w ij.2]) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      exact (Finset.mem_filter.mp ht).2
    exact affineSpan_pair_le_of_mem_of_mem (f _ (left_mem_affineSpan_pair _ _ _))
      (f _ (right_mem_affineSpan_pair _ _ _))
  have inj : Set.InjOn (traceOn w) ↑(determined w) :=
    fun L hl M hm e => le_antisymm (sub L hl M e) (sub M hm L e.symm)
  change (determined w).card = _
  rw [← Finset.card_image_of_injOn inj]
  apply congrArg Finset.card
  unfold determined codes
  rw [Finset.image_image]
  have hp : (Finset.univ.filter fun ij : I × I =>
      ij.1 < ij.2 ∧ w ij.1 ≠ w ij.2) = pairs v := by
    ext x
    simp [pairs, w, lift_inj.eq_iff]
  rw [hp]
  apply Finset.image_congr
  intro ij hij
  have h : v ij.1 ≠ v ij.2 := (Finset.mem_filter.mp hij).2.2
  ext k
  simp only [Function.comp_apply, traceOn, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [incidence (w ij.1) (w ij.2) (w k) (lift_inj.ne h)]
  simp only [w, Function.comp_apply, liftZ, det]
  norm_cast

noncomputable def witness : I → Plane := liftZ ∘ X

theorem original : d witness = 18 := (transfer X).trans start

theorem replacement (i : I) : d (Function.update witness i (0,0)) = 14 := by
  have h : Function.update witness i (0,0) = liftZ ∘ Function.update X i (0,0) := by
    funext j
    by_cases he : j = i
    · subst j
      simp [liftZ]
    · simp [Function.update_of_ne he, witness]
  rw [h, transfer, changed]

noncomputable def total {n : ℕ} (v : Fin n → Plane) (z : Plane) : ℕ :=
  ∑ i, d (Function.update v i z)

theorem sum_replacements : total witness (0,0) = 112 := by
  simp [total, replacement]

/-- A constant is admissible when it works for every tuple and replacement point. -/
def Admissible (n : ℕ) (K : ℝ) : Prop :=
  ∀ (v : Fin n → Plane) (z : Plane), (d v : ℝ) ≤ K * (total v z : ℝ)

noncomputable def proposed (n : ℕ) : ℝ := ((n : ℝ) - 2 + 2 / (n : ℝ))⁻¹

theorem violation :
    (d witness : ℝ) > proposed 8 * (total witness (0,0) : ℝ) := by
  rw [original, sum_replacements]
  norm_num [proposed]

theorem lower_bound (K : ℝ) (h : Admissible 8 K) : 9 / 56 ≤ K := by
  have e := h witness (0,0)
  rw [original, sum_replacements] at e
  norm_num at e
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 56)]
  linear_combination e / 2

theorem inadmissible : ¬ Admissible 8 (proposed 8) :=
  fun h => (not_le_of_gt violation) (h witness (0,0))

/-- The conjectured best-constant assertion already fails for the real plane. -/
theorem disproof :
    ¬ (∀ n : ℕ, 2 ≤ n → IsLeast {K : ℝ | Admissible n K} (proposed n)) :=
  fun h => inadmissible (h 8 (by decide)).1

#print axioms lower_bound
#print axioms violation
#print axioms disproof
end Lines
