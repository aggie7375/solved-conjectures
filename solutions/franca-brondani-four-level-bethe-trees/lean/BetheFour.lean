import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Four-level generalized Bethe trees. Degree convention of Yan and Wang, arXiv:2201.01101, p. 2. -/
namespace Bethe

-- The rational root test for the monic eigenvector-sum cubic.
lemma integerRoot (a b : ℤ) (q : ℚ)
    (hp : (q:ℝ)^3 + (q:ℝ)^2 + (1-a-b)*(q:ℝ) + 1-a = 0) :
    ∃ t : ℤ, (q:ℝ) = t := by
  have h : (q:ℝ) = (q.num:ℝ) / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  rw [h] at hp
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  field_simp at hp
  have hi : q.num^3 = (q.den:ℤ) *
      (-q.num^2 - (1-a-b)*q.num*q.den - (1-a)*(q.den:ℤ)^2) := by
    suffices (q.num:ℝ)^3 = (q.den:ℝ) *
        (-(q.num:ℝ)^2 - (1-(a:ℝ)-b)*q.num*q.den - (1-(a:ℝ))*(q.den:ℝ)^2) by
      exact_mod_cast this
    linarith
  have hd : (q.den:ℤ) ∣ q.num^3 := ⟨_,hi⟩
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_natCast, Int.natAbs_pow] at hd'
  have he : q.den = 1 := Nat.eq_one_of_dvd_one
    (q.reduced.symm.pow_right 3 |>.dvd_of_dvd_mul_left (by simpa using hd'))
  exact ⟨q.num,by simpa [he] using h⟩

lemma noInteger (a b c t : ℤ) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hp : t^3+t^2+(1-a-b)*t+1-a = 0)
    (hq : t^4-(a+b+c)*t^2+a*c = 0) : False := by
  let h := b-(t^2+1-a)
  have e : b = (t+1)*h := by unfold h; linear_combination hp
  have f : (t*h-1)*c = -(h+1)*t^2 := by
    unfold h
    linear_combination -hq - c*hp
  rcases lt_or_ge t 0 with neg|pos
  · have ht : t ≤ -2 := by
      by_contra! h'
      have : t = -1 := by omega
      rw [this] at e
      linarith
    have hh : h ≤ -1 := by
      by_contra! h'
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show t+1 ≤ 0 by omega) (show 0 ≤ h by omega)]
    have hm : 0 < t*h-1 := by nlinarith [mul_nonneg_of_nonpos_of_nonpos (show t+2 ≤ 0 by omega) (show h+1 ≤ 0 by omega)]
    have hd : t*h-1 ∣ -(h+1) := by
      refine ⟨c*h^2+(h+1)*(t*h+1), ?_⟩
      linear_combination -h^2*f
    have hn : 0 < -(h+1) := by
      by_contra! h'
      have : h = -1 := by omega
      nlinarith [mul_pos hm (show 0 < c by omega), show -(h+1)*t^2 = 0 by rw [this]; ring]
    have := Int.le_of_dvd hn hd
    nlinarith [mul_pos_of_neg_of_neg (show t+1 < 0 by omega) (show h < 0 by omega)]
  · have hh : 1 ≤ h := by
      by_contra! h'
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t+1 by omega) (show h ≤ 0 by omega)]
    by_cases ht : t = 0
    · rw [ht] at f
      linarith
    have hm : 0 ≤ t*h-1 := by nlinarith [mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ h by omega)]
    nlinarith [mul_nonneg hm (show 0 ≤ c by omega),
      mul_neg_of_neg_of_pos (show -(h+1) < 0 by omega) (sq_pos_of_ne_zero ht)]

-- Eliminate the quartic and cubic to a quadratic, then a linear equation.
def L (a b c : ℤ) := c^2*(1-b)-(a-1)*c-b*(c-b)
def K (a b c : ℤ) := c^2-(a-1)*c-b*(a*c+1-a)

lemma nonzero (a b c : ℤ) (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hk : K a b c = 0) : L a b c ≠ 0 := by
  unfold K at hk
  have h : c ≤ a*c+1-a := by nlinarith
  have h' : b < c := by
    by_contra! hbc
    nlinarith [mul_le_mul hbc h (show 0 ≤ c by omega) (show 0 ≤ b by omega)]
  unfold L
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) (show 1-b ≤ 0 by omega)
  nlinarith

theorem sum_ne (a b c : ℤ) (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (x : ℝ) (hq : x^4-((a:ℝ)+b+c)*x^2+a*c = 0) :
    x^3+x^2+(1-(a:ℝ)-b)*x+1-a ≠ 0 := by
  intro hp
  have r : (c:ℝ)*x^2+b*x-((a:ℝ)*c+1-a) = 0 := by
    linear_combination (x-1)*hp - hq
  have s : (L a b c:ℝ)*x + K a b c = 0 := by
    unfold L K
    push_cast
    linear_combination (c:ℝ)^2*hp - ((c:ℝ)*x+c-b)*r
  have hn : (L a b c:ℝ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul,zero_add] at s
    exact nonzero a b c ha hb hc (by exact_mod_cast s) (by exact_mod_cast hz)
  let q : ℚ := -(K a b c:ℚ)/L a b c
  have he : x = (q:ℝ) := by
    unfold q
    push_cast
    apply (eq_div_iff hn).mpr
    linarith
  rw [he] at hp hq
  obtain ⟨t, ht⟩ := integerRoot a b q hp
  rw [ht] at hp hq
  exact noInteger a b c t hb hc (by exact_mod_cast hp) (by exact_mod_cast hq)
end Bethe
namespace Bethe

-- Coordinates of an arbitrary real vector on the four levels.
-- Each vertex is indexed by its path of child indices from the root.
structure Vec (a b c : ℕ) where
  root : ℝ
  first : Fin a → ℝ
  second : Fin a → Fin b → ℝ
  third : Fin a → Fin b → Fin c → ℝ

variable {a b c : ℕ}

def mass (v : Vec a b c) : ℝ :=
  v.root + (∑ i, v.first i) + (∑ i, ∑ j, v.second i j) +
    ∑ i, ∑ j, ∑ k, v.third i j k

-- Ax = t x written vertex by vertex. Nonzero mass implies a nonzero vector.
def AdjEq (v : Vec a b c) (t : ℝ) : Prop :=
  (∑ i, v.first i) = t*v.root ∧
  (∀ i, v.root + (∑ j, v.second i j) = t*v.first i) ∧
  (∀ i j, v.first i + (∑ k, v.third i j k) = t*v.second i j) ∧
  (∀ i j k, v.second i j = t*v.third i j k)

def Main (a b c : ℕ) (t : ℝ) : Prop :=
  ∃ v : Vec a b c, AdjEq v t ∧ mass v ≠ 0

def quartic (a b c : ℕ) (t : ℝ) : ℝ :=
  t^4-((a:ℝ)+b+c)*t^2+a*c

lemma necessary (t : ℝ) (h : Main a b c t) : quartic a b c t = 0 := by
  obtain ⟨v,⟨e0,e1,e2,e3⟩,hm⟩ := h
  have r1 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin a)) = Finset.univ)
    (fun i _ => e1 i)
  have r2 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin a)) = Finset.univ)
    (fun i _ => Finset.sum_congr (rfl : (Finset.univ : Finset (Fin b)) = Finset.univ) (fun j _ => e2 i j))
  have r3 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin a)) = Finset.univ)
    (fun i _ => Finset.sum_congr (rfl : (Finset.univ : Finset (Fin b)) = Finset.univ)
      (fun j _ => Finset.sum_congr (rfl : (Finset.univ : Finset (Fin c)) = Finset.univ) (fun k _ => e3 i j k)))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at r1 r2 r3
  have hn : v.root ≠ 0 := by
    intro hz
    apply hm
    rw [hz,mul_zero] at e0
    rw [hz,mul_zero,zero_add,e0,mul_zero] at r1
    rw [e0,mul_zero,zero_add,r1,mul_zero] at r2
    unfold mass
    rw [hz,e0,r1,r2]
    norm_num
  apply (mul_eq_zero.mp (show quartic a b c t * v.root = 0 from ?_)).resolve_right hn
  unfold quartic
  linear_combination (-t^3+(b:ℝ)*t+c*t)*e0 + ((c:ℝ)-t^2)*r1 - t*r2 - r3

-- Explicit vector scaled by the size of the leaf level.
def witness (a b c : ℕ) (t : ℝ) : Vec a b c :=
  ⟨(a:ℝ)*b*c, fun _ => (b:ℝ)*c*t, fun _ _ => (c:ℝ)*(t^2-a),
    fun _ _ _ => t^3-((a:ℝ)+b)*t⟩

theorem main_iff (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (t : ℝ) :
    Main a b c t ↔ quartic a b c t = 0 := by
  refine ⟨necessary t, fun h => ⟨witness a b c t, ?_, ?_⟩⟩
  · unfold quartic at h
    simp only [AdjEq, witness, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    refine ⟨by ring, fun _ => by ring, fun _ _ => by ring, fun _ _ _ => ?_⟩
    linear_combination -h
  · have he : mass (witness a b c t) =
        (a:ℝ)*b*c*(t^3+t^2+(1-(a:ℝ)-b)*t+1-a) := by
      simp only [mass, witness, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [he]
    apply mul_ne_zero (by positivity)
    have hp := sum_ne (a:ℤ) b c (by omega) (by omega) (by omega) t
    push_cast at hp
    exact hp h
end Bethe
namespace Bethe

theorem four (a b c : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧
      ∀ t : ℝ, Main a b c t ↔ t = -v ∨ t = -u ∨ t = u ∨ t = v := by
  let s : ℝ := a + (b:ℝ) + c
  let p : ℝ := (a:ℝ)*c
  have hp : 0 < p := by unfold p; positivity
  have hs : 0 < s := by unfold s; positivity
  have hd : 0 < s^2 - 4*p := by
    unfold s p
    have hab : 0 < (a:ℝ)*b := by positivity
    have hbc : 0 < (b:ℝ)*c := by positivity
    nlinarith [sq_nonneg ((a:ℝ)-c)]
  let r := Real.sqrt (s^2-4*p)
  have hr : 0 < r := Real.sqrt_pos.mpr hd
  have hr2 : r^2 = s^2-4*p := Real.sq_sqrt hd.le
  have hlt : r < s := by nlinarith
  let u := Real.sqrt ((s-r)/2)
  let v := Real.sqrt ((s+r)/2)
  have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hu2 : u^2 = (s-r)/2 := Real.sq_sqrt (by linarith)
  have hv2 : v^2 = (s+r)/2 := Real.sq_sqrt (by linarith)
  refine ⟨u,v,hu,by nlinarith,fun t => ?_⟩
  have eq : quartic a b c t = ((t+v)*(t-v))*((t+u)*(t-u)) := by
    change t^4-s*t^2+p = _
    rw [show (t+v)*(t-v) = t^2-v^2 by ring, show (t+u)*(t-u) = t^2-u^2 by ring, hu2,hv2]
    linear_combination hr2/4
  rw [main_iff ha hb hc, eq]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- The four-level case in the original degree parameters. -/
theorem four_main_eigenvalues (d₁ d₂ d₃ : ℕ)
    (h₁ : 2 ≤ d₁) (h₂ : 2 ≤ d₂) (h₃ : 2 ≤ d₃) :
    ∃ S : Finset ℝ, S.card = 4 ∧
      ∀ t : ℝ, t ∈ S ↔ Main d₁ (d₂-1) (d₃-1) t := by
  classical
  obtain ⟨u,v,hu,hv,h⟩ := four d₁ (d₂-1) (d₃-1) h₁ (by omega) (by omega)
  refine ⟨{-v,-u,u,v}, ?_, fun t => ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      norm_num <;> grind
  · simp only [Finset.mem_insert, Finset.mem_singleton, h]
end Bethe
#print axioms Bethe.four_main_eigenvalues
#check @Bethe.four_main_eigenvalues
