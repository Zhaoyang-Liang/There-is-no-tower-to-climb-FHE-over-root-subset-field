import Artifact.Support.Analysis.RadialWeight
import Artifact.Support.Combinatorics.RadialProduct
import Mathlib.Tactic.Positivity

/-! # Lower bounds on distance weights for separated interpolation nodes -/

namespace RSFBase

variable {k m : ℕ}

/-- Early distances are small and occur with negative exponents. Later
distances are bounded below and occur with nonnegative exponents. -/
theorem radialWeight_lower (hk : 2 ≤ k) (hm : 0 < m) (a : Fin (k - 1))
    {d : ℝ} (hd : 0 < d)
    (hnear : a.val < (k - 1) / 2 → d ≤ 16 * (k : ℝ) / m)
    (hfar : (k - 1) / 2 ≤ a.val → 1 / (8 * (k : ℝ)) ≤ d) :
    (1 / (16 * (k : ℝ))) ^ (4 * k) * (m : ℝ) ^ (2 * (k - 2) - 4 * a.val) ≤
      radialWeight k a.val d := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h₀ : 0 ≤ 1 / (16 * (k : ℝ)) := by positivity
  have h₁ : 1 / (16 * (k : ℝ)) ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ (by linarith)
  by_cases ha : a.val < (k - 1) / 2
  · have h : 4 * a.val ≤ 2 * (k - 2) := by omega
    have hi : 1 / (16 * (k : ℝ)) * m ≤ d⁻¹ := by
      rw [div_mul_eq_mul_div, one_mul, ← inv_div]
      exact inv_anti₀ hd (hnear ha)
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one h₀ h₁ (by omega : 2 * (k - 2) - 4 * a.val ≤ 4 * k))
      (by positivity))
    rw [← mul_pow]
    apply le_trans (pow_le_pow_left₀ (by positivity) hi _)
    rw [inv_pow, pow_sub₀ _ hd.ne' h, ← div_eq_mul_inv, inv_div, radialWeight]
  · have h : 2 * (k - 2) ≤ 4 * a.val := by omega
    have hl : 1 / (16 * (k : ℝ)) ≤ d :=
      (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 8 * k) (by linarith)).trans
        (hfar (le_of_not_gt ha))
    rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one, radialWeight, div_eq_mul_inv (d ^ _),
      ← pow_sub₀ _ hd.ne' h]
    exact (pow_le_pow_of_le_one h₀ h₁ (by omega : 4 * a.val - 2 * (k - 2) ≤ 4 * k)).trans (pow_le_pow_left₀ h₀ hl _)

/-- The truncated exponents vanish on the entire tail. -/
theorem sum_truncated_radial_exponents (hk : 2 ≤ k) :
    (∑ a : Fin (k - 1), (2 * (k - 2) - 4 * a.val)) =
      k.choose 2 - (k - 1 - (k - 1) / 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (k - 2) - 4 * i),
    ← sum_initial_radial_exponents hk]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro i _ hi
  rw [Finset.mem_range] at hi
  exact Nat.sub_eq_zero_of_le (by omega)

/-- The near distances contribute the power of m, while all far distances
make a contribution bounded below in terms of k alone. -/
theorem prod_radialWeight_lower (hk : 2 ≤ k) (hm : 0 < m) (d : Fin (k - 1) → ℝ)
    (hd : ∀ a, 0 < d a)
    (hnear : ∀ a, a.val < (k - 1) / 2 → d a ≤ 16 * (k : ℝ) / m)
    (hfar : ∀ a, (k - 1) / 2 ≤ a.val → 1 / (8 * (k : ℝ)) ≤ d a) :
    (1 / (16 * (k : ℝ))) ^ (4 * k * (k - 1)) *
      (m : ℝ) ^ (k.choose 2 - (k - 1 - (k - 1) / 2)) ≤
      ∏ a, radialWeight k a.val (d a) := by
  have h := Finset.prod_le_prod (s := Finset.univ) (fun a _ => by positivity)
    (fun a _ => radialWeight_lower hk hm a (hd a) (hnear a) (hfar a))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, sum_truncated_radial_exponents hk] at h
  exact h

end RSFBase
