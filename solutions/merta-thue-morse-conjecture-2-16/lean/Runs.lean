module

public import Density

@[expose] public section
noncomputable section
open PowerSeries Finset
namespace Merta216

variable (p : ℕ) [hp : Fact p.Prime]

/-- Transfer a known zero of U to its predecessor in C, including index zero. -/
theorem pred_zero (n : ℕ) (h : coeff (n+1) (Merta.U p) = 0) : Merta.c p n = 0 := by
  by_contra hc
  exact nonzero_U p n hc h

/-- Explicit blocks of p^j consecutive zeros. -/
theorem zero_block (j r : ℕ) (hr : r < p^j) :
    Merta.c p ((p^3-1)*p^j-1+r) = 0 := by
  have h := forbidden p j 0 r hr
  rw [mul_zero, zero_add] at h
  have hb := cube_large p
  have ht : 0 < (p^3-1)*p^j := Nat.mul_pos (by omega) (Nat.pow_pos hp.out.pos)
  apply pred_zero
  rwa [show (p^3-1)*p^j-1+r+1 = (p^3-1)*p^j+r by omega]

theorem long_zeros (L : ℕ) :
    ∃ a : ℕ, ∀ j : ℕ, j < L → Merta.c p (a+j) = 0 :=
  ⟨(p^3-1)*p^L-1, fun j hj => zero_block p L j
    (lt_trans hj (Nat.lt_pow_self hp.out.one_lt))⟩

theorem periodic_zero (a : ℕ) : Merta.c p (p^3*a+(p^3-2)) = 0 := by
  have h := forbidden p 0 a 0 (by simp)
  rw [pow_zero, mul_one, zero_add, add_zero] at h
  have := cube_large p
  apply pred_zero
  rwa [show p^3*a+(p^3-2)+1 = p^3*a+(p^3-1) by omega]

/-- Distance from any starting point to the next forced zero in a periodic band. -/
theorem band {f : ℕ → ZMod p} (B l u : ℕ) (hl : l ≤ u) (hu : u < B)
    (zeros : ∀ a i : ℕ, l ≤ i → i ≤ u → f (B*a+i) = 0) (s : ℕ) :
    ∃ j : ℕ, j ≤ B - 1 - u + l ∧ f (s+j) = 0 := by
  let a := s / B
  let r := s % B
  have he : B*a + r = s := Nat.div_add_mod _ _
  have hr : r < B := Nat.mod_lt _ (by omega)
  by_cases h : r < l
  · exact ⟨l-r, by omega, by rw [show s+(l-r) = B*a+l by omega]; exact zeros a l le_rfl hl⟩
  by_cases h' : r ≤ u
  · exact ⟨0, by omega, by rw [add_zero, ← he]; exact zeros a r (by omega) h'⟩
  refine ⟨B-r+l, by omega, ?_⟩
  have eq : s+(B-r+l) = B*(a+1)+l := by rw [Nat.mul_succ]; omega
  rw [eq]
  exact zeros (a+1) l le_rfl hl

/-- A bound for every run of nonzero entries, even with varying symbols. -/
def limit (p : ℕ) := if 3 < p then (p+3)/2 else p^3-1

theorem nearby_zero (s : ℕ) : ∃ j : ℕ, j ≤ limit p ∧ Merta.c p (s+j) = 0 := by
  unfold limit
  split_ifs with h
  · obtain ⟨j,hj,hz⟩ := band p (f := Merta.c p) p ((p+1)/2) (p-2)
      (by omega) (by omega) (Merta.conjecture_2_15 p h) s
    exact ⟨j, by omega, hz⟩
  · have := cube_large p
    obtain ⟨j,hj,hz⟩ := band p (f := Merta.c p) (p^3) (p^3-2) (p^3-2)
      le_rfl (by omega) (by
        intro a i hi hi'
        rw [show i = p^3-2 by omega]
        exact periodic_zero p a) s
    exact ⟨j, by omega, hz⟩

theorem bound_nonzero (s L : ℕ) (run : ∀ j : ℕ, j < L → Merta.c p (s+j) ≠ 0) :
    L ≤ limit p := by
  obtain ⟨j,hj,hz⟩ := nearby_zero p s
  by_contra! h
  exact run j (by omega) hz

/-- Even a symbol which never occurs has a well-defined maximum length, zero. -/
theorem maximum (v : ZMod p) (hv : v ≠ 0) :
    ∃ M : ℕ, (∃ a : ℕ, ∀ j : ℕ, j < M → Merta.c p (a+j) = v) ∧
      (∀ a L : ℕ, (∀ j : ℕ, j < L → Merta.c p (a+j) = v) → L ≤ M) ∧
      M ≤ limit p := by
  classical
  let S := (range (limit p + 1)).filter fun L =>
    ∃ a : ℕ, ∀ j : ℕ, j < L → Merta.c p (a+j) = v
  have hn : S.Nonempty := ⟨0, mem_filter.mpr
    ⟨mem_range.mpr (Nat.succ_pos _), 0, fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
  have hm := mem_filter.mp (S.max'_mem hn)
  refine ⟨S.max' hn, hm.2, ?_, Nat.le_of_lt_succ (mem_range.mp hm.1)⟩
  intro a L h
  have hb := bound_nonzero p a L (fun j hj => by rw [h j hj]; exact hv)
  exact S.le_max' L (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb), a, h⟩)

end Merta216
