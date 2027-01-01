import Artifact.Article.Fields.Trinomial
import Mathlib.Algebra.Polynomial.RingDivision

/-! # One-pass reduction and absolute coefficient weights for the trinomial -/

namespace RSF
open Polynomial

variable {m i j D : ℕ}

/-- Low powers pass through unchanged. -/
theorem X_pow_mod_intTrinomial_low (hm : 2 ≤ m) (hi : i < m) :
    (X ^ i : ℤ[X]) %ₘ intTrinomial m = X ^ i := by
  apply (modByMonic_eq_self_iff (intTrinomial_monic hm)).mpr
  rw [degree_X_pow, degree_eq_natDegree (intTrinomial_monic hm).ne_zero, intTrinomial_degree hm]
  exact_mod_cast hi

/-- A single reduction of a high power suffices when both shifted powers
are already below the degree of the trinomial. -/
theorem X_pow_mod_intTrinomial_high (hm : 2 ≤ m) (hj : j + 1 < m) :
    (X ^ (m + j) : ℤ[X]) %ₘ intTrinomial m = X ^ (j + 1) - C 2 * X ^ j := by
  have he : (X ^ (m + j) : ℤ[X]) =
      intTrinomial m * X ^ j + (X ^ (j + 1) - C 2 * X ^ j) := by
    rw [intTrinomial, pow_add, pow_succ]
    ring
  rw [he, add_modByMonic, self_mul_modByMonic (intTrinomial_monic hm), zero_add]
  apply (modByMonic_eq_self_iff (intTrinomial_monic hm)).mpr
  rw [degree_eq_natDegree (intTrinomial_monic hm).ne_zero, intTrinomial_degree hm]
  apply (degree_sub_le _ _).trans_lt
  rw [degree_X_pow, degree_C_mul_X_pow j (by decide : (2 : ℤ) ≠ 0)]
  exact max_lt (by exact_mod_cast hj) (by exact_mod_cast (show j < m by omega))

/-- In one coordinate the input exponents run through i, …, i+D. The
unreduced contribution and the contribution of weight −2 cannot coexist.
The second high contribution has weight 1. -/
theorem sum_abs_coeff_mod_intTrinomial (hm : 2 ≤ m) (hi : i < m) (hD : D < m)
    (d : ℕ) :
    (∑ t : Fin (D + 1), |((X ^ (i + t.val) : ℤ[X]) %ₘ intTrinomial m).coeff d|) ≤ 3 := by
  let a := if d < i then m + d - i else d - i
  let b := m + d - (i + 1)
  rw [Fin.sum_univ_eq_sum_range (fun t => |((X ^ (i + t) : ℤ[X]) %ₘ intTrinomial m).coeff d|)]
  calc
    _ ≤ ∑ t ∈ Finset.range (D + 1), ((if t = a then 2 else 0 : ℤ) +
        if t = b then 1 else 0) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      by_cases hl : i + t < m
      · rw [X_pow_mod_intTrinomial_low hm hl, coeff_X_pow]
        by_cases hd : d = i + t
        · have ha : t = a := by unfold a; split <;> omega
          rw [ite_eq_left hd, ite_eq_left ha]
          split <;> decide
        · rw [ite_eq_right hd, abs_zero]
          split_ifs <;> decide
      · let j := i + t - m
        have hj : j + 1 < m := by unfold j; omega
        have he : i + t = m + j := by unfold j; omega
        rw [he, X_pow_mod_intTrinomial_high hm hj, coeff_sub, coeff_C_mul,
          coeff_X_pow, coeff_X_pow]
        by_cases h1 : d = j + 1
        · have hb : t = b := by unfold b; omega
          rw [ite_eq_left h1, ite_eq_right (by omega : ¬ d = j), ite_eq_left hb]
          split <;> decide
        · rw [ite_eq_right h1]
          by_cases h2 : d = j
          · have ha : t = a := by unfold a; split <;> omega
            rw [ite_eq_left h2, ite_eq_left ha]
            split <;> decide
          · rw [ite_eq_right h2]
            split_ifs <;> decide
    _ ≤ 3 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      split_ifs <;> decide

end RSF
