import Artifact.Support.Probability.UniformTail.LogSquare

/-! # Three rational interpolation nodes for the log-square comparison -/

noncomputable section
namespace RSFBase.UniformTail
open Finset

theorem prefix_check {t p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 14/15)
    (hs : 14 * p^13 ≤ 3*t^2)
    (h : ∀ n ≤ 11, 0 ≤ ∑ i ∈ range n, difference t p i) : PrefixNonneg t p := by
  have ht (n : ℕ) (hn : 11 ≤ n) : ((n:ℝ)+3) * p^(n+2) ≤ 3*t^2 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num; exact hs
    | succ n hn ih =>
      rw [Nat.cast_succ, pow_succ p (n+2), mul_comm (p^(n+2)), ← mul_assoc]
      have hn' : (11:ℝ) ≤ n := by exact_mod_cast hn
      refine le_trans ?_ ih
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n+1 ≤ 11
    · exact h _ hn
    rw [sum_range_succ]
    refine add_nonneg ih (mul_nonneg (logCoeff_nonneg _) (sub_nonneg.mpr ?_))
    exact (le_div_iff₀' (by positivity)).mpr (ht n (by omega))

set_option maxHeartbeats 4000000 in
theorem prefix_0 : PrefixNonneg (3/4) (3/4) := by
  refine prefix_check (by norm_num) (by norm_num) (by norm_num) ?_
  intro n hn
  interval_cases n <;> norm_num [sum_range_succ, difference, logCoeff]

set_option maxHeartbeats 4000000 in
theorem prefix_1 : PrefixNonneg (92/100) (855/1000) := by
  refine prefix_check (by norm_num) (by norm_num) (by norm_num) ?_
  intro n hn
  interval_cases n <;> norm_num [sum_range_succ, difference, logCoeff]

set_option maxHeartbeats 4000000 in
theorem prefix_2 : PrefixNonneg 1 (888/1000) := by
  refine prefix_check (by norm_num) (by norm_num) (by norm_num) ?_
  intro n hn
  interval_cases n <;> norm_num [sum_range_succ, difference, logCoeff]

end RSFBase.UniformTail
