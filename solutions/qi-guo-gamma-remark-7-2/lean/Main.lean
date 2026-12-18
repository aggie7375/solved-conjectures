module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

public section

namespace QiGuo

open Real

/-- Qi and Guo, arXiv:1001.1495v2, Remark 7(2), equation (4.14). -/
noncomputable def f (τ x : ℝ) : ℝ :=
  if x = 1 then -(1 + τ) * eulerMascheroniConstant
  else log (Gamma x) / (log (x ^ 2 + τ) - log (x + τ))

/-- Apply the strict tangent bound to a ratio and its reciprocal. -/
private lemma bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) / b < log b - log a ∧ log b - log a < (b - a) / a := by
  have hb := ha.trans hab
  have lower := log_lt_sub_one_of_pos (div_pos ha hb) (ne_of_lt ((div_lt_one hb).2 hab))
  have upper := log_lt_sub_one_of_pos (div_pos hb ha) (ne_of_gt ((one_lt_div ha).2 hab))
  rw [log_div ha.ne' hb.ne'] at lower
  rw [log_div hb.ne' ha.ne'] at upper
  rw [sub_div, div_self hb.ne', sub_div, div_self ha.ne']
  constructor <;> linarith

private lemma gamma_eight : Gamma 8 = 5040 := by simp [Nat.factorial]

private lemma numerators : 4 * log (Gamma 9) < 5 * log (Gamma 8) := by
  have g9 : Gamma 9 = 8 * Gamma 8 := by
    rw [gamma_eight]
    norm_num [Nat.factorial]
  have h := log_lt_log (by norm_num : (0 : ℝ) < 8 ^ 4)
    (by norm_num : (8 : ℝ) ^ 4 < 5040)
  rw [log_pow] at h
  rw [g9, gamma_eight, log_mul (by norm_num) (by norm_num)]
  norm_num at h
  linarith

/-- A whole ray of parameters gives the same reversal. -/
theorem reversal {τ : ℝ} (hτ : 2547 ≤ τ) : f τ 9 < f τ 8 := by
  have p : 0 < 8 + τ := by linarith
  have q : 0 < 81 + τ := by linarith
  have h8 := bounds p (show 8 + τ < 64 + τ by linarith)
  have h9 := bounds (show 0 < 9 + τ by linarith) (show 9 + τ < 81 + τ by linarith)
  rw [show 64 + τ - (8 + τ) = 56 by ring] at h8
  rw [show 81 + τ - (9 + τ) = 72 by ring] at h9
  have scale : 5 * (56 / (8 + τ)) ≤ 4 * (72 / (81 + τ)) := by
    field_simp
    linarith
  have d8 := log_lt_log p (show 8 + τ < 64 + τ by linarith)
  have d9 := log_lt_log (show 0 < 9 + τ by linarith) (show 9 + τ < 81 + τ by linarith)
  have ratio : 5 * (log (64 + τ) - log (8 + τ)) <
      4 * (log (81 + τ) - log (9 + τ)) := by linarith [h8.2, h9.1]
  have pos : 0 < log (Gamma 8) := by
    apply log_pos
    rw [gamma_eight]
    norm_num
  unfold f
  rw [ite_eq_right (by norm_num : (9 : ℝ) ≠ 1), ite_eq_right (by norm_num : (8 : ℝ) ≠ 1),
    show (9 : ℝ) ^ 2 = 81 by norm_num, show (8 : ℝ) ^ 2 = 64 by norm_num]
  apply (div_lt_div_iff₀ (sub_pos.mpr d9) (sub_pos.mpr d8)).2
  linarith only [mul_lt_mul_of_pos_right numerators (sub_pos.mpr d8),
    mul_lt_mul_of_pos_left ratio pos]

theorem counterexample : f 3000 9 < f 3000 8 := reversal (by norm_num)

theorem disproof : ¬ ∀ τ : ℝ, 0 < τ → StrictMonoOn (f τ) (Set.Ioi 0) := by
  intro h
  exact (h 3000 (by norm_num) (show (8 : ℝ) ∈ Set.Ioi 0 from by norm_num)
    (show (9 : ℝ) ∈ Set.Ioi 0 from by norm_num) (by norm_num)).asymm counterexample

#print axioms reversal
#print axioms counterexample
#print axioms disproof

end QiGuo
