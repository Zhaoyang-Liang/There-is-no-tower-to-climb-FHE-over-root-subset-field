import Artifact.Support.LinearAlgebra.SchurPolynomial

/-! # Partial products of Vandermonde factors -/

namespace RSFBase
open MvPolynomial Matrix

variable {k m : ℕ} {R : Type*} [CommRing R]

/-- Index each Vandermonde factor exactly once, with its determinant sign. -/
def vandermondePairs (k : ℕ) : Finset (Fin k × Fin k) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun a => a.1 < a.2)

@[simp] theorem mem_vandermondePairs {a : Fin k × Fin k} :
    a ∈ vandermondePairs k ↔ a.1 < a.2 := by simp [vandermondePairs]

@[simp] theorem card_vandermondePairs (k : ℕ) :
    (vandermondePairs k).card = k.choose 2 := by
  rw [vandermondePairs, Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]

theorem prod_vandermondePairs (v : Fin k → R) :
    (∏ a ∈ vandermondePairs k, (v a.2 - v a.1)) = (vandermonde v).det := by
  rw [vandermondePairs, Finset.prod_filter, Finset.prod_product, Matrix.det_vandermonde]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show Finset.Ioi i = Finset.univ.filter (fun j => i < j) by ext; simp, Finset.prod_filter]

/-- Every partial product has degree at most k-1 in each variable. We can
check divisibility over ℤ, then specialize to any coefficient ring. -/
theorem degreeOf_vandermonde_prod_le {s : Finset (Fin k × Fin k)}
    (hs : s ⊆ vandermondePairs k) (i : Fin k) :
    degreeOf i (∏ a ∈ s, ((X a.2 : MvPolynomial (Fin k) R) - X a.1)) ≤ k - 1 := by
  let V := (vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det
  let D := ∏ a ∈ s, ((X a.2 : MvPolynomial (Fin k) ℤ) - X a.1)
  have hV : V ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr X_injective
  have hdvd : D ∣ V := by
    rw [show V = _ from (prod_vandermondePairs (X : Fin k → MvPolynomial (Fin k) ℤ)).symm]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs
  have hd : degreeOf i D ≤ degreeOf i V := by
    obtain ⟨Q, hQ⟩ := hdvd
    rw [hQ] at hV ⊢
    rw [degreeOf_mul_eq (left_ne_zero_of_mul hV) (right_ne_zero_of_mul hV)]
    exact Nat.le_add_right _ _
  have hmap : degreeOf i (MvPolynomial.map (algebraMap ℤ R) D) ≤ degreeOf i D := by
    rw [degreeOf_def, degreeOf_def]
    exact Multiset.count_le_of_le _ degrees_map_le
  rw [show degreeOf i V = k - 1 from degreeOf_det_vandermonde_X i] at hd
  simpa only [D, map_prod, map_sub, map_X] using hmap.trans hd

/-- A partial product applied to a polynomial of individual degrees at most
m-k stays in the box of individual degrees at most m-1. -/
theorem degreeOf_vandermonde_prod_mul_le (h : k ≤ m) (P : MvPolynomial (Fin k) R)
    (hP : ∀ i, degreeOf i P ≤ m - k) {s : Finset (Fin k × Fin k)}
    (hs : s ⊆ vandermondePairs k) (i : Fin k) :
    degreeOf i ((∏ a ∈ s, (X a.2 - X a.1)) * P) ≤ m - 1 := by
  apply (degreeOf_mul_le i _ P).trans
  apply (Nat.add_le_add (degreeOf_vandermonde_prod_le (R := R) hs i) (hP i)).trans
  have hi := i.isLt
  omega

end RSFBase
