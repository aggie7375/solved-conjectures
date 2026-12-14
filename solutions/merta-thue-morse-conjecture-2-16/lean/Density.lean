module

public import Block
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open PowerSeries Finset Filter Topology
namespace Merta216

/-- All k-block suffixes that avoid the largest digit in base B. -/
def allowed (B : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => ((range (B-1)) ×ˢ allowed B k).image (fun z => z.1 * B^k + z.2)

theorem allowed_card (B k : ℕ) : (allowed B k).card ≤ (B-1)^k := by
  induction k with
  | zero => simp [allowed]
  | succ k ih =>
    rw [allowed, pow_succ']
    refine le_trans card_image_le ?_
    rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ ih

variable (p : ℕ) [hp : Fact p.Prime]

theorem cube_gt : 1 < p^3 := by have := cube_large p; omega

/-- An arbitrary prefix a can precede the suffix w. -/
theorem suffix (k a w : ℕ) (hw : w < (p^3)^k)
    (h : coeff (a*(p^3)^k + w) (Merta.U p) ≠ 0) :
    w ∈ allowed (p^3) k := by
  induction k generalizing a w with
  | zero =>
    simp only [pow_zero] at hw
    simp [allowed, show w = 0 by omega]
  | succ k ih =>
    let B := p^3
    let q := B^k
    let z := w / q
    let r := w % q
    have pos : 0 < q := Nat.pow_pos (Nat.pow_pos hp.out.pos)
    have hr : r < q := Nat.mod_lt _ pos
    have hz : z < B := (Nat.div_lt_iff_lt_mul pos).mpr (by
      change w < B * B^k
      rw [← pow_succ']
      exact hw)
    have split : z*q + r = w := by
      rw [mul_comm]
      exact Nat.div_add_mod w q
    have hh : coeff ((a * B + z) * q + r) (Merta.U p) ≠ 0 := by
      rw [add_mul, add_assoc, split, mul_assoc]
      change coeff (a * (B * B^k) + w) (Merta.U p) ≠ 0
      rw [← pow_succ']
      exact h
    have hsmall : z < B - 1 := by
      by_contra hc
      have eq : z = B-1 := by omega
      apply hh
      have eq' : q = p^(3*k) := (pow_mul p 3 k).symm
      rw [eq, add_mul, add_assoc, eq', mul_assoc, mul_comm a, mul_comm B (p^(3*k)),
        ← pow_add]
      exact forbidden p (3*k) a r (by rwa [← eq'])
    rw [allowed, mem_image]
    exact ⟨(z,r), mem_product.mpr ⟨mem_range.mpr hsmall, ih (a*B+z) r hr hh⟩, split⟩

theorem nonzero_U (m : ℕ) (hm : Merta.c p m ≠ 0) : coeff (m+1) (Merta.U p) ≠ 0 := by
  have pos : 0 < m := by
    by_contra! h
    apply hm
    rw [Merta.c, show m = 0 by omega, coeff_zero_eq_constantCoeff_apply, Merta.inverse_zero]
  rw [Merta.U_shift p m pos]
  exact neg_ne_zero.mpr hm

open scoped Classical in
def countNZ (N : ℕ) := ((range N).filter fun m => Merta.c p m ≠ 0).card

theorem count_bound (N k : ℕ) (hk : N < (p^3)^k) :
    countNZ p N ≤ (p^3-1)^k := by
  refine le_trans ?_ (allowed_card (p^3) k)
  unfold countNZ
  apply Finset.card_le_card_of_injOn (fun m => m+1)
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_filter.mp hm
    apply suffix p k 0 (m+1) (by have := mem_range.mp h1; omega)
    rw [zero_mul, zero_add]
    exact nonzero_U p m h2
  · intro x _ y _ h
    exact Nat.succ.inj h


/-- Geometric upper bound that also covers incomplete blocks. -/
theorem ratio_bound (N : ℕ) (hN : 0 < N) :
    (countNZ p N : ℝ) / N ≤
    ((↑(p^3-1 : ℕ) : ℝ)) * ((↑(p^3-1 : ℕ) : ℝ) / (↑(p^3 : ℕ) : ℝ))^(Nat.log (p^3) N) := by
  let B := p^3
  let k := Nat.log B N
  have h1 : countNZ p N ≤ (B-1)^(k+1) :=
    count_bound p N _ (Nat.lt_pow_succ_log_self (cube_gt p) N)
  have h2 : B^k ≤ N := Nat.pow_log_le_self B hN.ne'
  have h3 : 0 < B := lt_trans Nat.zero_lt_one (cube_gt p)
  calc
    _ ≤ ((↑(B-1 : ℕ) : ℝ))^(k+1) / (B : ℝ)^k := by
      apply div_le_div₀
      · positivity
      · exact_mod_cast h1
      · positivity
      · exact_mod_cast h2
    _ = _ := by rw [pow_succ', div_pow, mul_div_assoc]

theorem density_nonzero :
    Tendsto (fun N : ℕ => (countNZ p N : ℝ) / N) atTop (𝓝 0) := by
  let B := p^3
  let r : ℝ := (↑(B-1 : ℕ) : ℝ) / (B : ℝ)
  have hb : 1 < B := cube_gt p
  have hr : r < 1 := by
    apply (div_lt_one (by exact_mod_cast (show 0 < B by omega) : (0:ℝ) < ↑B)).mpr
    exact_mod_cast (show B-1 < B by omega)
  have hlog : Tendsto (Nat.log B) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (B^k)] with n hn
    exact Nat.le_log_of_pow_le hb hn
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ r by unfold r; positivity) hr).comp hlog).const_mul (↑(B-1 : ℕ) : ℝ)
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact ratio_bound p n hn

/-- Natural frequency along all initial intervals [0,N). -/
theorem density_zero :
    Tendsto (fun N : ℕ => (((range N).filter fun m => Merta.c p m = 0).card : ℝ) / N)
      atTop (𝓝 1) := by
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub (density_nonzero p)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h : ((range N).filter fun m => Merta.c p m = 0).card + countNZ p N = N := by
    unfold countNZ
    exact (Finset.card_filter_add_card_filter_not (s := range N)
      (fun m => Merta.c p m = 0)).trans (card_range N)
  have e := congrArg (fun n : ℕ => (n : ℝ)) h
  simp only [Nat.cast_add] at e
  have hn : (N : ℝ) ≠ 0 := by positivity
  apply sub_eq_iff_eq_add.mpr
  rw [← add_div, e, div_self hn]

end Merta216
