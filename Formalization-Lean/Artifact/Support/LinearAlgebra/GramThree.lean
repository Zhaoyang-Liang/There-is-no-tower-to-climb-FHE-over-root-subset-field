import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-! # A lower bound for the real part of a three-row Gram determinant -/

namespace RSFBase

private theorem re_triple_product_le {x y z : ℂ} {a b c : ℝ}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hz : ‖z‖ ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -(a * b * c) ≤ (x * y * z).re ∧ (x * y * z).re ≤ a * b * c := by
  apply abs_le.mp
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul hx hy (norm_nonneg _) ha) hz (norm_nonneg _) (mul_nonneg ha hb)

/-- The three transpositions cost at most c² each and the two three-cycles
at most c³ each. The argument permits zero weights and does not need symmetry. -/
theorem gram_three_lower {A : Matrix (Fin 3) (Fin 3) ℂ} {w : Fin 3 → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, A i i = (w i : ℂ) ^ 2)
    (h : ∀ i j, i ≠ j → ‖A i j‖ ≤ c * (w i * w j)) :
    (1 - 3 * c ^ 2 - 2 * c ^ 3) * (w 0 ^ 2 * w 1 ^ 2 * w 2 ^ 2) ≤ A.det.re := by
  have hp (i j : Fin 3) := mul_nonneg hc (mul_nonneg (hw i) (hw j))
  have hn (i : Fin 3) : ‖A i i‖ ≤ w i ^ 2 := by
    rw [hd, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hw i)]
  have he : (A 0 0 * A 1 1 * A 2 2).re = w 0 ^ 2 * w 1 ^ 2 * w 2 ^ 2 := by
    rw [hd, hd, hd, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h₁ := (re_triple_product_le (hn 0) (h 1 2 (by decide)) (h 2 1 (by decide))
    (sq_nonneg _) (hp _ _)).2
  have h₂ := (re_triple_product_le (h 0 1 (by decide)) (h 1 0 (by decide)) (hn 2)
    (hp _ _) (hp _ _)).2
  have h₃ := (re_triple_product_le (h 0 1 (by decide)) (h 1 2 (by decide)) (h 2 0 (by decide))
    (hp _ _) (hp _ _)).1
  have h₄ := (re_triple_product_le (h 0 2 (by decide)) (h 1 0 (by decide)) (h 2 1 (by decide))
    (hp _ _) (hp _ _)).1
  have h₅ := (re_triple_product_le (h 0 2 (by decide)) (hn 1) (h 2 0 (by decide))
    (hp _ _) (sq_nonneg _)).2
  simp only [Matrix.det_fin_three, Complex.add_re, Complex.sub_re, he]
  linear_combination h₁ + h₂ + h₃ + h₄ + h₅

end RSFBase
