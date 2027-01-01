import Artifact.Support.Analysis.MonomialRow
import Artifact.Article.Bases.IntegralEvaluation
import Artifact.Article.Fields.RootBounds

/-! # Monomial symmetric row norms with explicit constants -/

namespace RSF

open RSFBase Set

variable {k m : ℕ}

/-- For bounded powers, the matrix row norm is comparable to the square root
of the number of columns. No distinctness of the inputs is required. -/
theorem monomialMatrix_row_bounds_of_norms (h : k ≤ m) {v : Fin m → ℂ}
    (h₁ : ∀ i, 1 ≤ ‖v i‖) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i, ‖v i‖ ^ m ≤ B)
    (T : powersetCard (Fin m) k) :
    (Real.sqrt k.factorial)⁻¹ * Real.sqrt (m.choose k) ≤
        Real.sqrt (∑ U, ‖monomialMatrix h v T U‖ ^ 2) ∧
      Real.sqrt (∑ U, ‖monomialMatrix h v T U‖ ^ 2) ≤
        (k.factorial * B ^ k) * Real.sqrt (m.choose k) := by
  let _ := Fintype.ofEquiv _ (tupleSubsetEquiv h).symm
  let x := selectedValues v T
  have hx (i : Fin k) : 1 ≤ ‖x i‖ := h₁ _
  have hp (i : Fin k) (j : Fin (m-k+1)) : ‖x i‖ ^ j.val ≤ B :=
    (pow_le_pow_right₀ (hx i) (show j.val ≤ m by omega)).trans (hu _)
  have he : (∑ U, ‖monomialMatrix h v T U‖ ^ 2) =
      ∑ a : RectTuple k m, ‖monomialSymmValue (fun i => (a i).val) x‖ ^ 2 :=
    Equiv.sum_comp (tupleSubsetEquiv h).symm
      (fun a => ‖monomialSymmValue (fun i => (a i).val) x‖ ^ 2)
  rw [he]
  constructor
  · have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hf), ← Real.sqrt_mul hf.le]
    exact Real.sqrt_le_sqrt (monomial_row_lower h x hx)
  · have he' := Real.sqrt_le_sqrt (monomial_row_upper h x hB hp)
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (mul_nonneg
      (Nat.cast_nonneg _) (pow_nonneg hB _)), mul_comm] at he'
    exact he'

/-- The monomial estimate of Lemma 22, with constants 1/√(k!) and k! · 4^k. -/
theorem monomialMatrix_row_bounds (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    {v : Fin m → ℂ} (hr : ∀ i, v i ^ m - v i + 2 = 0) (T : powersetCard (Fin m) k) :
    (Real.sqrt k.factorial)⁻¹ * Real.sqrt (m.choose k) ≤
        Real.sqrt (∑ U, ‖monomialMatrix h v T U‖ ^ 2) ∧
      Real.sqrt (∑ U, ‖monomialMatrix h v T U‖ ^ 2) ≤
        (k.factorial * (4 : ℝ) ^ k) * Real.sqrt (m.choose k) :=
  monomialMatrix_row_bounds_of_norms h (fun i => (norm_root_gt_one (hr i)).le) (by norm_num)
    (fun i => (root_pow_norm_lt_four hm hev (hr i)).le) T

end RSF
