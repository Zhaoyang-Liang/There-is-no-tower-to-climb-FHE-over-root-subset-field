import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! # Propagation of absolute error through natural powers -/

namespace RSFBase

/-- Factor the power difference into a single error and a geometric sum.
The radius only needs to bound the reference value. -/
theorem norm_pow_sub_pow_le_of_error {K : Type*} [NormedField K] {x y : K}
    {R E : ℝ} (hy : ‖y‖ ≤ R) (he : ‖x - y‖ ≤ E) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * E * (R + E) ^ (n - 1) := by
  have hE : 0 ≤ E := (norm_nonneg _).trans he
  have hx : ‖x‖ ≤ R + E := (norm_le_norm_sub_add x y).trans
    ((add_le_add he hy).trans_eq (add_comm _ _))
  have hy' := hy.trans (le_add_of_nonneg_right hE)
  have hxy : 0 ≤ R + E := (norm_nonneg _).trans hx
  have hs : ‖∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)‖ ≤
      (n : ℝ) * (R + E) ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range n, (R + E) ^ (n - 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_pow, norm_pow]
        have h := Finset.mem_range.mp hi
        refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx i)
          (pow_le_pow_left₀ (norm_nonneg y) hy' _) (by positivity) (by positivity)).trans_eq ?_
        rw [← pow_add, Nat.add_sub_of_le (show i ≤ n - 1 by omega)]
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← geom_sum₂_mul, norm_mul]
  exact (mul_le_mul hs he (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- A real-part bound controls all powers of an approximate complex
exponential, independently of the imaginary part of its exponent. -/
theorem norm_pow_sub_exp_le {F z : ℂ} {a E : ℝ}
    (hz : |z.re| ≤ a) (ha : a < 1) (hF : ‖F - Complex.exp z‖ ≤ E) (n : ℕ) :
    ‖F ^ n - Complex.exp ((n : ℂ) * z)‖ ≤ (n : ℝ) * E * (1 / (1 - a) + E) ^ (n - 1) := by
  have h : ‖Complex.exp z‖ ≤ 1 / (1 - a) := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans hz)).trans
      (Real.exp_bound_div_one_sub_of_interval ((abs_nonneg _).trans hz) ha)
  rw [Complex.exp_nat_mul]
  exact norm_pow_sub_pow_le_of_error h hF n

end RSFBase
