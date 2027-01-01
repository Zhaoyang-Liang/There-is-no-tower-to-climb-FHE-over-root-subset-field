import Artifact.Article.Certificates.SchurRowFactors

/-! # Deterministic residual certificate for a Vandermonde Gram entry -/

namespace RSF

/-- The finite geometric sum, cleared of its denominator and reduced by
the two trinomial equations. No division or separation assumption is needed. -/
theorem gram_entry_identity {R : Type*} [CommRing R] {m : ℕ} {x y : R}
    (hx : x ^ m - x + 2 = 0) (hy : y ^ m - y + 2 = 0) :
    (∑ j : Fin m, x ^ j.val * y ^ j.val) * (x * y - 1) = (x - 2) * (y - 2) - 1 := by
  have hroot (z : R) (hz : z ^ m - z + 2 = 0) : z ^ m = z - 2 := by
    calc
      _ = z ^ m - z + 2 + (z - 2) := by ring
      _ = _ := by rw [hz, zero_add]
  simp only [← mul_pow]
  rw [Fin.sum_univ_eq_sum_range (fun j => (x * y) ^ j), geom_sum_mul, mul_pow,
    hroot x hx, hroot y hy]

/-- Separate the tested residual at approximate roots from the two root errors
and the change in the product. -/
theorem gram_entry_residual_bound {m : ℕ} {x y : ℂ}
    (hx : x ^ m - x + 2 = 0) (hy : y ^ m - y + 2 = 0) (a b c : ℂ) :
    ‖(∑ j : Fin m, x ^ j.val * y ^ j.val) - c‖ * ‖x * y - 1‖ ≤
      ‖c * (a * b - 1) - ((a - 2) * (b - 2) - 1)‖ +
        ‖1 - c‖ * ‖x * y - a * b‖ + 2 * (‖x - a‖ + ‖y - b‖) := by
  have he : ((∑ j : Fin m, x ^ j.val * y ^ j.val) - c) * (x * y - 1) =
      -(c * (a * b - 1) - ((a - 2) * (b - 2) - 1)) +
        (1 - c) * (x * y - a * b) - 2 * ((x - a) + (y - b)) := by
    rw [sub_mul, gram_entry_identity hx hy]
    ring
  rw [← norm_mul, he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_neg, norm_mul]
  · rw [norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)

/-- With the stated integer tolerances the tested entry is within one millionth
of the exact geometric sum, for any exponent m. -/
theorem gram_entry_close {m : ℕ} {x y a b c : ℂ}
    (hx : x ^ m - x + 2 = 0) (hy : y ^ m - y + 2 = 0)
    (hxa : ‖x - a‖ ≤ 1 / 10 ^ 18) (hyb : ‖y - b‖ ≤ 1 / 10 ^ 18)
    (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) (hc : ‖c‖ ≤ 300)
    (hd : 1 / 10 ^ 5 ≤ ‖a * b - 1‖)
    (hr : ‖c * (a * b - 1) - ((a - 2) * (b - 2) - 1)‖ ≤ 1 / 10 ^ 12) :
    ‖(∑ j : Fin m, x ^ j.val * y ^ j.val) - c‖ ≤ 1 / 10 ^ 6 := by
  have hy' : ‖y‖ ≤ 3 := by linarith [norm_le_norm_sub_add y b]
  have hp : ‖x * y - a * b‖ ≤ 5 / 10 ^ 18 := by
    rw [show x * y - a * b = (x - a) * y + a * (y - b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul hxa hy' (norm_nonneg _) (by norm_num))
      (mul_le_mul ha hyb (norm_nonneg _) (by norm_num))).trans (by norm_num)
  have hd' : 9 / 10 ^ 6 ≤ ‖x * y - 1‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (a * b) (x * y) 1
    rw [norm_sub_rev (a * b) (x * y)] at h
    linarith only [h, hd, hp]
  have hc' : ‖1 - c‖ ≤ 301 := by
    have h := norm_sub_le (1 : ℂ) c
    rw [norm_one] at h
    linarith
  have he := gram_entry_residual_bound hx hy a b c
  have ht := mul_le_mul hc' hp (norm_nonneg _) (by norm_num)
  apply le_of_mul_le_mul_right _ (show 0 < ‖x * y - 1‖ by linarith only [hd'])
  linarith only [he, ht, hr, hxa, hyb, hd']

end RSF
