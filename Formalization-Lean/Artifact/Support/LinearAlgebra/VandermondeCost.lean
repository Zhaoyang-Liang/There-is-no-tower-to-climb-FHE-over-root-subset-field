import Artifact.Support.LinearAlgebra.DifferenceCost
import Artifact.Support.LinearAlgebra.VandermondeDegree

/-! # Uniform addition counts for Vandermonde multiplication and division -/

namespace RSFBase
open MvPolynomial Matrix

variable {T R : Type*} [CommRing R] {k m : ℕ}

/-- One pass over the coefficient array for every difference factor.
For the forward computation it is enough to read the truncated input. -/
theorem coeffArray_prod_difference_cost (m : ℕ) (P : T → MvPolynomial (Fin k) R)
    (s : Finset (Fin k × Fin k)) :
    AddCost (s.card * m ^ k) (coeffArray m P)
      (coeffArray m (fun x => (∏ a ∈ s, (X a.2 - X a.1)) * P x)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_mul, Finset.prod_empty, one_mul]
    exact AddCost.copy fun j => Or.inr ⟨j, rfl⟩
  | @insert a s ha ih =>
    simp only [Finset.card_insert_of_notMem ha, Nat.succ_mul, Finset.prod_insert ha, mul_assoc]
    exact ih.trans (coeffArray_difference_cost m _ a.2 a.1)

/-- Reverse a partial product of distinct Vandermonde factors. All intermediate
coefficient arrays fit in the box, including the input to each reverse pass. -/
theorem coeffArray_vandermonde_prod_inverse_cost (h : k ≤ m)
    (P : T → MvPolynomial (Fin k) R) (hP : ∀ x i, degreeOf i (P x) ≤ m - k)
    {s : Finset (Fin k × Fin k)} (hs : s ⊆ vandermondePairs k) :
    AddCost (s.card * m ^ k)
      (coeffArray m (fun x => (∏ a ∈ s, (X a.2 - X a.1)) * P x)) (coeffArray m P) := by
  have hb {u : Finset (Fin k × Fin k)} (hu : u ⊆ vandermondePairs k) (x : T) (i : Fin k) :
      degreeOf i ((∏ a ∈ u, (X a.2 - X a.1)) * P x) < m := by
    have hm : 0 < m := (Nat.zero_le i.val).trans_lt (i.isLt.trans_le h)
    exact (degreeOf_vandermonde_prod_mul_le h (P x) (hP x) hu i).trans_lt
      (Nat.sub_lt hm Nat.one_pos)
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_mul, Finset.prod_empty, one_mul]
    exact AddCost.copy fun j => Or.inr ⟨j, rfl⟩
  | @insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.mp hs
    have hne := (mem_vandermondePairs.mp ha').ne'
    have hstep := coeffArray_difference_inverse_cost m _ hne (hb hs') (by
      simpa only [Finset.prod_insert ha, mul_assoc] using hb hs)
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    simpa only [Finset.prod_insert ha, mul_assoc] using hstep.trans (ih hs')

/-- The full Vandermonde multiplication requires at most k choose two passes. -/
theorem coeffArray_vandermonde_cost (m : ℕ) (P : T → MvPolynomial (Fin k) R) :
    AddCost (k.choose 2 * m ^ k) (coeffArray m P)
      (coeffArray m (fun x => (vandermonde (X : Fin k → MvPolynomial (Fin k) R)).det * P x)) := by
  simpa only [card_vandermondePairs, prod_vandermondePairs] using
    coeffArray_prod_difference_cost m P (vandermondePairs k)

/-- Recover the original coefficient array at the same cost as multiplication. -/
theorem coeffArray_vandermonde_inverse_cost (h : k ≤ m) (P : T → MvPolynomial (Fin k) R)
    (hP : ∀ x i, degreeOf i (P x) ≤ m - k) :
    AddCost (k.choose 2 * m ^ k)
      (coeffArray m (fun x => (vandermonde (X : Fin k → MvPolynomial (Fin k) R)).det * P x))
      (coeffArray m P) := by
  simpa only [card_vandermondePairs, prod_vandermondePairs] using
    coeffArray_vandermonde_prod_inverse_cost h P hP (s := vandermondePairs k)
      (Finset.Subset.refl _)

end RSFBase
