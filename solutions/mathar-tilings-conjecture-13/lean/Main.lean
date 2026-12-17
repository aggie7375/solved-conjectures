module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Ring

/-! Mathar, arXiv:1311.6135v1, Definitions 2–3 and Conjecture 13. -/
@[expose] public section
namespace Mathar
open PowerSeries
noncomputable section

abbrev Row := List ℕ
abbrev Board := Fin 4 → Row

-- A zero marks a cell of a vertical tile. Positive labels give the
-- left-to-right cell positions in a horizontal tile.
def vertical (r : Row) : Row := 0 :: r
def horizontal (r : Row) : Row := 1 :: 2 :: 3 :: 4 :: r

inductive Tiled : Row → Prop
  | empty : Tiled []
  | v {r} : Tiled r → Tiled (vertical r)
  | h {r} : Tiled r → Tiled (horizontal r)

def mask (r : Row) := r.map (· == 0)

def Covers (n : ℕ) (b : Board) : Prop :=
  ∀ i, Tiled (b i) ∧ (b i).length = n ∧ mask (b i) = mask (b 0)

-- Scan two adjacent rows. The flag records whether two horizontal
-- bars ended in the previous column. Two new starts complete a meeting.
def scan : Bool → Row → Row → ℕ
  | p, a :: r, b :: s =>
    (if p && (a == 1) && (b == 1) then 1 else 0) +
      scan ((a == 4) && (b == 4)) r s
  | _, _, _ => 0

def crossings (b : Board) : ℕ :=
  scan false (b 0) (b 1) + scan false (b 1) (b 2) + scan false (b 2) (b 3)

def Good (n : ℕ) := { b : Board // Covers n b ∧ crossings b = 3 }
def T₃ (n : ℕ) := Nat.card (Good n)

theorem aligned {r s : Row} (hr : Tiled r) (hs : Tiled s)
    (hm : mask r = mask s) : r = s := by
  induction hr generalizing s with
  | empty => cases hs <;> simp_all [mask, vertical, horizontal]
  | v _ ih =>
    cases hs with
    | v h => exact congrArg vertical (ih h (by simpa [mask, vertical] using hm))
    | _ => simp [mask, vertical, horizontal] at hm
  | h _ ih =>
    cases hs with
    | h h => exact congrArg horizontal (ih h (by simpa [mask, horizontal] using hm))
    | _ => simp [mask, vertical, horizontal] at hm

-- Enumerate the possible rows of a given length.
def rows : ℕ → Finset Row
  | 0 => {[]}
  | n+1 => (rows n).image vertical ∪
    (if n+1 ≥ 4 then (rows (n-3)).image horizontal else ∅)

theorem mem_rows (n : ℕ) (r : Row) : r ∈ rows n ↔ Tiled r ∧ r.length = n := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    cases n with
    | zero => simp [rows]; rintro rfl; exact .empty
    | succ n =>
      rw [rows, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨s, hs, rfl⟩ | hs)
        · obtain ⟨t,l⟩ := (ih n (by omega) s).mp hs
          exact ⟨.v t, by simp [vertical,l]⟩
        · split at hs
          · obtain ⟨s,hmem,rfl⟩ := Finset.mem_image.mp hs
            obtain ⟨t,l⟩ := (ih (n-3) (by omega) s).mp hmem
            exact ⟨.h t, by simp [horizontal]; omega⟩
          · simp at hs
      · rintro ⟨t,l⟩
        cases t with
        | empty => simp at l
        | @v s h => exact Or.inl ⟨s, (ih n (by omega) s).mpr
            ⟨h, by simpa [vertical] using l⟩, rfl⟩
        | @h s h =>
          simp [horizontal] at l
          right
          rw [ite_eq_left (by omega)]
          exact Finset.mem_image.mpr ⟨s, (ih (n-3) (by omega) s).mpr ⟨h, by omega⟩, rfl⟩

def selected (n : ℕ) (p : Bool) (k : ℕ) :=
  (rows n).filter fun r => scan p r r = k

def rowEquiv (n : ℕ) : Good n ≃ ↥(selected n false 1) where
  toFun b := ⟨b.val 0, by
    obtain ⟨hc,hx⟩ := b.property
    have e (i) : b.val i = b.val 0 := aligned (hc i).1 (hc 0).1 (hc i).2.2
    unfold crossings at hx
    rw [e 1, e 2, e 3] at hx
    exact Finset.mem_filter.mpr ⟨(mem_rows _ _).mpr ⟨(hc 0).1,(hc 0).2.1⟩, by omega⟩⟩
  invFun r := ⟨fun _ => r.val, by
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp r.property
    obtain ⟨ht,hl⟩ := (mem_rows _ _).mp hm
    exact ⟨fun _ => ⟨ht,hl,rfl⟩, by simp [crossings,hs]⟩⟩
  left_inv b := by
    have h := b.property.1
    exact Subtype.ext (funext fun i => (aligned (h i).1 (h 0).1 (h i).2.2).symm)
  right_inv _ := rfl

theorem finite_good (n : ℕ) : Finite (Good n) :=
  Finite.of_equiv _ (rowEquiv n).symm


theorem count_eq (n : ℕ) : T₃ n = (selected n false 1).card := by
  unfold T₃
  rw [Nat.card_congr (rowEquiv n), Nat.card_eq_fintype_card, Fintype.card_coe]

def afterH (n : ℕ) (p : Bool) (k : ℕ) :=
  (rows n).filter fun r => scan p (horizontal r) (horizontal r) = k

theorem count_step (n : ℕ) (p : Bool) (k : ℕ) :
    (selected (n+1) p k).card = (selected n false k).card +
      if 4 ≤ n+1 then (afterH (n-3) p k).card else 0 := by
  have v (r : Row) : scan p (vertical r) (vertical r) = scan false r r := by
    simp [scan,vertical]
  have vi : Function.Injective vertical := by intro a b; simp [vertical]
  have hi : Function.Injective horizontal := by intro a b; simp [horizontal]
  unfold selected afterH
  rw [rows, Finset.filter_union, Finset.filter_image]
  split
  · rw [Finset.filter_image, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ vi, Finset.card_image_of_injective _ hi]
    · simp only [v]
    · apply Finset.disjoint_left.mpr
      intro r hr hs
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
      simp [vertical,horizontal] at hs
  · simp [v, Finset.card_image_of_injective _ vi]

abbrev Series := PowerSeries ℚ

def S (p : Bool) (k : ℕ) : Series :=
  mk fun n => ((selected n p k).card : ℚ)

def H (p : Bool) (k : ℕ) : Series :=
  mk fun n => ((afterH n p k).card : ℚ)

theorem step (p : Bool) (k : ℕ) :
    S p k = (if k = 0 then 1 else 0) + X * S false k + X^4 * H p k := by
  ext n
  cases n with
  | zero =>
    by_cases hk : k = 0
    · simp [S, selected, rows, Finset.filter_singleton, scan, hk, coeff_zero_eq_constantCoeff, constantCoeff_mk]
    · simp [S, selected, rows, scan, hk, Ne.symm hk, coeff_zero_eq_constantCoeff,
        constantCoeff_mk]
  | succ n =>
    rw [map_add, map_add, coeff_succ_X_mul, coeff_X_pow_mul']
    have h : coeff (n+1) (if k = 0 then (1 : Series) else 0) = 0 := by
      split <;> simp [coeff_one]
    rw [h,zero_add]
    simp only [S,H,coeff_mk,count_step,Nat.cast_add, Nat.cast_ite, Nat.cast_zero]
    split <;> simp [show n+1-4 = n-3 by omega]

theorem h_false (k : ℕ) : H false k = S true k := by
  ext n
  simp [H,S,afterH,selected,horizontal,scan]

theorem h_zero : H true 0 = 0 := by
  ext n
  simp [H,afterH,horizontal,scan]

theorem h_one : H true 1 = S true 0 := by
  ext n
  simp [H,S,afterH,selected,horizontal,scan]

def D : Series := 1 - X - X^5

theorem aux_zero : D * S true 0 = 1 := by
  have a := step false 0
  have b := step true 0
  simp only [h_false,h_zero,ite_true,mul_zero,add_zero] at a b
  calc
    _ = S true 0 - X * S true 0 - X^5 * S true 0 := by unfold D; ring
    _ = 1 := by
      conv => lhs; lhs; lhs; rw [b, a]
      rw [← b]
      ring

theorem aux_one : D * S false 1 = X^8 * S true 0 := by
  have a := step false 1
  have b := step true 1
  simp [h_false,h_one] at a b
  calc
    _ = S false 1 - X * S false 1 - X^5 * S false 1 := by unfold D; ring
    _ = _ := by
      conv => lhs; lhs; lhs; rw [a,b]
      ring

def denominator : Series := (1 - X + X^2)^2 * (1 - X^2 - X^3)^2

theorem cleared : (mk fun n => (T₃ n : ℚ)) * denominator = X^8 := by
  have e : (mk fun n => (T₃ n : ℚ)) = S false 1 := by
    ext n
    simp [S, count_eq]
  rw [e, show denominator = D^2 by unfold denominator D; ring]
  calc
    _ = D * (D * S false 1) := by ring
    _ = X^8 * (D * S true 0) := by rw [aux_one]; ring
    _ = _ := by rw [aux_zero, mul_one]

/-- Equation (37) as an equality in the rational formal power series ring. -/
theorem conjecture13 :
    (mk fun n => (T₃ n : ℚ)) =
      X^8 * (((1 - X + X^2)^2 * (1 - X^2 - X^3)^2 : Series)⁻¹) := by
  have h : constantCoeff denominator ≠ 0 := by simp [denominator]
  change _ = X^8 * denominator⁻¹
  rw [← cleared, mul_assoc, PowerSeries.mul_inv_cancel _ h, mul_one]

end
end Mathar

#print axioms Mathar.conjecture13
