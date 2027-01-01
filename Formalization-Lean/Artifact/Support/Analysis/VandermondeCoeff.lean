import Artifact.Support.LinearAlgebra.VandermondeDegree
import Artifact.Support.Analysis.CoeffDifference

/-! # Coefficient norm bounds for Vandermonde multiplication -/

namespace RSFBase
open MvPolynomial Matrix

variable {k m : ℕ}

/-- Each difference of variables costs at most four in squared norm. -/
theorem coeffNormSq_prod_X_sub_X_mul_le {ι : Type*} (P : MvPolynomial ι ℂ)
    (s : Finset (ι × ι)) :
    coeffNormSq ((∏ a ∈ s, (X a.2 - X a.1)) * P) ≤ 4 ^ s.card * coeffNormSq P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_assoc, Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
    exact (coeffNormSq_X_sub_X_mul_le _ a.2 a.1).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- The inverse estimate holds throughout multiplication, including for a
partial product. The factor two at each step comes from disjoint boundaries. -/
theorem pow_two_mul_coeffNormSq_le_vandermonde_prod_mul (h : k ≤ m)
    (P : MvPolynomial (Fin k) ℂ) (hP : ∀ i, degreeOf i P ≤ m - k)
    {s : Finset (Fin k × Fin k)} (hs : s ⊆ vandermondePairs k) :
    2 ^ s.card * coeffNormSq P ≤ ((m : ℝ) ^ 2) ^ s.card *
      coeffNormSq ((∏ a ∈ s, (X a.2 - X a.1)) * P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.mp hs
    have hl := mem_vandermondePairs.mp ha'
    let Q := (∏ b ∈ s, (X b.2 - X b.1)) * P
    have hQ : degreeOf a.2 Q < m := by
      have hb : degreeOf a.2 Q ≤ m - 1 := degreeOf_vandermonde_prod_mul_le h P hP hs' _
      have hk := a.2.isLt
      omega
    have hstep := twice_coeffNormSq_le_X_sub_X_mul Q hl.ne' (Or.inl hQ)
    rw [Finset.prod_insert ha, mul_assoc, Finset.card_insert_of_notMem ha]
    calc
      _ = 2 * (2 ^ s.card * coeffNormSq P) := by rw [pow_succ', mul_assoc]
      _ ≤ 2 * (((m : ℝ) ^ 2) ^ s.card * coeffNormSq Q) :=
        mul_le_mul_of_nonneg_left (ih hs') (by norm_num)
      _ = ((m : ℝ) ^ 2) ^ s.card * (2 * coeffNormSq Q) := mul_left_comm _ _ _
      _ ≤ ((m : ℝ) ^ 2) ^ s.card * ((m : ℝ) ^ 2 * coeffNormSq ((X a.2 - X a.1) * Q)) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg (sq_nonneg _) _)
      _ = _ := by rw [pow_succ ((m : ℝ) ^ 2) s.card, mul_assoc]

/-- Upper estimate for the full Vandermonde determinant. -/
theorem coeffNormSq_det_vandermonde_mul_le (P : MvPolynomial (Fin k) ℂ) :
    coeffNormSq ((vandermonde (X : Fin k → MvPolynomial (Fin k) ℂ)).det * P) ≤
      4 ^ k.choose 2 * coeffNormSq P := by
  simpa only [prod_vandermondePairs, card_vandermondePairs] using
    coeffNormSq_prod_X_sub_X_mul_le P (vandermondePairs k)

/-- Recover the coefficient norm before Vandermonde multiplication. -/
theorem coeffNormSq_le_det_vandermonde_mul (h : k ≤ m) (P : MvPolynomial (Fin k) ℂ)
    (hP : ∀ i, degreeOf i P ≤ m - k) :
    coeffNormSq P ≤ ((m : ℝ) ^ 2) ^ k.choose 2 *
      coeffNormSq ((vandermonde (X : Fin k → MvPolynomial (Fin k) ℂ)).det * P) := by
  have hb := pow_two_mul_coeffNormSq_le_vandermonde_prod_mul h P hP
    (s := vandermondePairs k) (Finset.Subset.refl _)
  rw [prod_vandermondePairs, card_vandermondePairs] at hb
  exact (le_mul_of_one_le_left (coeffNormSq_nonneg P) (one_le_pow₀ (by norm_num))).trans hb

end RSFBase
