import Artifact.Article.Orders.PolynomialDiscriminant
import Artifact.Support.RootSubsetFields.FiberCount

/-! # Counting distinct reduced roots with their original labels -/

namespace RSF
open Polynomial RootSubsetFields

variable {m : ℕ} {ι L : Type*} [Fintype ι] [Field L]

private theorem reducedRoots_data (α : ι → L)
    (hf : subsetPoly α Finset.univ = X ^ m - X + C (2 : L)) :
    let f : L[X] := X ^ m - X + C 2
    f.Splits ∧ f.rootSet L = Set.range α ∧ f.natDegree = Nat.card ι := by
  classical
  dsimp only
  rw [← hf]
  refine ⟨Splits.prod fun i _ => Splits.X_sub_C (α i), ?_, ?_⟩
  · rw [rootSet_def, aroots_def, Algebra.algebraMap_self, map_id, roots_subsetPoly]
    ext x
    simp [Multiset.mem_map, Set.mem_range]
  · rw [natDegree_subsetPoly, Finset.card_univ, Nat.card_eq_fintype_card]

/-- In any residue characteristic, passing from labels to distinct roots
loses at most one element. -/
theorem reducedRoots_ncard (hm : 2 ≤ m) (hev : Even m) (α : ι → L)
    (hf : subsetPoly α Finset.univ = X ^ m - X + C (2 : L)) :
    Nat.card ι ≤ (Set.range α).ncard + 1 := by
  obtain ⟨hs, hr, hd⟩ := reducedRoots_data α hf
  have h := RSFBase.trinomial_ncard_add_one hm hev hs
  rw [natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow] at hd
  · rwa [hr, hd] at h
  · rw [natDegree_X, natDegree_X_pow]
    exact hm

/-- When the discriminant vanishes exactly one labelled value is lost. -/
theorem reducedRoots_ncard_of_disc_eq_zero (hm : 2 ≤ m) (hev : Even m) (α : ι → L)
    (hf : subsetPoly α Finset.univ = X ^ m - X + C (2 : L))
    (hD : (trinomialDiscFactor m : L) = 0) :
    (Set.range α).ncard = m - 1 := by
  obtain ⟨hs, hr, _⟩ := reducedRoots_data α hf
  rw [← hr]
  exact trinomial_reduction_ncard hm hev hD hs

/-- In characteristic two the derivative of the even-degree trinomial is
the constant -1, so all reduced labels remain distinct. -/
theorem reducedRoots_injective_char_two [CharP L 2] (hev : Even m) (α : ι → L)
    (hf : subsetPoly α Finset.univ = X ^ m - X + C (2 : L)) :
    Function.Injective α := by
  have hm : (m : L) = 0 := (CharP.cast_eq_zero_iff L 2 m).mpr hev.two_dvd
  have hs : (subsetPoly α Finset.univ).Separable := by
    rw [hf, Polynomial.Separable, derivative_add, derivative_sub, derivative_X_pow,
      derivative_X, derivative_C, hm, C_0, zero_mul, zero_sub, add_zero]
    exact ⟨0, -1, by simp⟩
  have h := nodup_roots hs
  rw [roots_subsetPoly] at h
  exact fun i j => Multiset.inj_on_of_nodup_map h i (Finset.mem_univ _) j (Finset.mem_univ _)

end RSF
