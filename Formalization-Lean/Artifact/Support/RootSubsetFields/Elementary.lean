import Artifact.Support.RootSubsetFields.Order
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Elementary symmetric generators of a root-subset field

Vieta's formula identifies the generators in degrees 1 through the subset size.
No separability, Galois or characteristic hypotheses are needed.
-/

noncomputable section
namespace RootSubsetFields

open Polynomial IntermediateField

variable {ι E : Type*} [Field E] (α : ι → E) (T : Finset ι)

/-- The elementary symmetric function of the selected roots, with their multiplicities. -/
def subsetESymm (j : ℕ) : E := (T.val.map α).esymm j

theorem subsetESymm_eq_sum (j : ℕ) :
    subsetESymm α T j = ∑ U ∈ T.powersetCard j, ∏ i ∈ U, α i :=
  Finset.esymm_map_val α T j

@[simp] theorem subsetESymm_zero : subsetESymm α T 0 = 1 := by
  simp [subsetESymm_eq_sum]

@[simp] theorem subsetESymm_one : subsetESymm α T 1 = ∑ i ∈ T, α i := by
  simp [subsetESymm_eq_sum, Finset.powersetCard_one]

@[simp] theorem natDegree_subsetPoly : (subsetPoly α T).natDegree = T.card := by
  rw [subsetPoly, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

/-- The coefficient of degree k-j is the signed j-th elementary symmetric function. -/
theorem subsetPoly_coeff_eq_esymm {j : ℕ} (hj : j ≤ T.card) :
    (subsetPoly α T).coeff (T.card - j) = (-1) ^ j * subsetESymm α T j := by
  have h := Multiset.prod_X_sub_C_coeff (T.val.map α)
    (k := T.card - j) (by simp)
  simpa only [Multiset.map_map, Function.comp_def, Multiset.card_map, Finset.card_val,
    Nat.sub_sub_self hj, subsetPoly, Finset.prod, subsetESymm] using h

theorem subsetESymm_eq_coeff {j : ℕ} (hj : j ≤ T.card) :
    subsetESymm α T j = (-1) ^ j * (subsetPoly α T).coeff (T.card - j) := by
  rw [subsetPoly_coeff_eq_esymm α T hj, ← mul_assoc, ← mul_pow]
  simp

/-- A subring contains all coefficients iff it contains the elementary symmetric
functions with indices in 1,...,k. The monic term and the zero tail are redundant. -/
theorem subsetPoly_coeff_mem_iff {S : Type*} [SetLike S E] [SubringClass S E] (A : S) :
    Set.range (subsetPoly α T).coeff ⊆ (A : Set E) ↔
      subsetESymm α T '' Set.Icc 1 T.card ⊆ (A : Set E) := by
  constructor
  · rintro h _ ⟨j, hj, rfl⟩
    rw [subsetESymm_eq_coeff α T hj.2]
    exact mul_mem (pow_mem (neg_mem (one_mem A)) _) (h (Set.mem_range_self _))
  · rintro h _ ⟨n, rfl⟩
    rcases lt_trichotomy n T.card with hn | hn | hn
    · have hcoeff := subsetPoly_coeff_eq_esymm α T (Nat.sub_le T.card n)
      rw [Nat.sub_sub_self hn.le] at hcoeff
      rw [hcoeff]
      exact mul_mem (pow_mem (neg_mem (one_mem A)) _)
        (h ⟨T.card - n, Set.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩, rfl⟩)
    · rw [hn, ← natDegree_subsetPoly α T, subsetPoly, (monic_prod_X_sub_C α T).coeff_natDegree]
      exact one_mem A
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_subsetPoly])]
      exact zero_mem A

/-- Vieta's expansion of the monic subset polynomial, including the j = 0 term. -/
theorem subsetPoly_eq_sum_esymm :
    subsetPoly α T = ∑ j ∈ Finset.range (T.card + 1),
      C ((-1) ^ j * subsetESymm α T j) * X ^ (T.card - j) := by
  simpa only [Multiset.map_map, Function.comp_def, Multiset.card_map, Finset.card_val,
    subsetPoly, Finset.prod, subsetESymm, map_mul, map_pow, map_neg, map_one, mul_assoc]
    using Multiset.prod_X_sub_X_eq_sum_esymm (T.val.map α)

/-- One can equivalently adjoin just the elementary symmetric generators e₁,...,eₖ. -/
theorem subsetField_eq_adjoin_esymm (F : Type*) [Field F] [Algebra F E]
    (α : ι → E) (T : Finset ι) :
    subsetField F α T =
      IntermediateField.adjoin F (subsetESymm α T '' Set.Icc 1 T.card) := by
  unfold subsetField
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, subsetPoly_coeff_mem_iff]
    exact IntermediateField.subset_adjoin F _
  · rw [IntermediateField.adjoin_le_iff, ← subsetPoly_coeff_mem_iff]
    exact IntermediateField.subset_adjoin F _

theorem subsetESymm_eq_zero_of_card_lt {j : ℕ} (hj : T.card < j) :
    subsetESymm α T j = 0 := by
  simp [subsetESymm_eq_sum, Finset.powersetCard_eq_empty.mpr hj]

/-- The j-th elementary symmetric function as an element of its own field. -/
def subsetESymmIn (F : Type*) [Field F] [Algebra F E] (α : ι → E) (T : Finset ι)
    (j : ℕ) : subsetField F α T :=
  ⟨subsetESymm α T j, by
    by_cases hj : j ≤ T.card
    · rw [subsetESymm_eq_coeff α T hj]
      exact mul_mem (pow_mem (neg_mem (one_mem _)) _)
        (IntermediateField.subset_adjoin F _ ⟨_, rfl⟩)
    · rw [subsetESymm_eq_zero_of_card_lt α T (lt_of_not_ge hj)]
      exact zero_mem _⟩

variable {F L : Type*} [Field F] [Algebra F E] [Field L] [Algebra F L]

/-- Coefficient-wise embeddings transport elementary symmetric generators as well. -/
theorem map_subsetESymmIn {U : Finset ι} (hU : U.card = T.card)
    (f : subsetField F α T →ₐ[F] L) (j : E →ₐ[F] L)
    (hf : ∀ n, f (coeffIn F α T n) = j ((subsetPoly α U).coeff n)) (r : ℕ) :
    f (subsetESymmIn F α T r) = j (subsetESymm α U r) := by
  by_cases hr : r ≤ T.card
  · have h : subsetESymmIn F α T r = (-1) ^ r * coeffIn F α T (T.card - r) := by
      apply Subtype.ext
      exact subsetESymm_eq_coeff α T hr
    rw [h, map_mul, map_pow, map_neg, map_one, hf,
      subsetESymm_eq_coeff α U (hU.symm ▸ hr), hU, map_mul, map_pow, map_neg, map_one]
  · have h : subsetESymmIn F α T r = 0 := by
      apply Subtype.ext
      exact subsetESymm_eq_zero_of_card_lt α T (lt_of_not_ge hr)
    rw [h, subsetESymm_eq_zero_of_card_lt α U (by omega), map_zero, map_zero]

/-- In characteristic zero the coefficient ring inside K is exactly ℤ[e₁,...,eₖ]. -/
theorem coefficientRing_eq_adjoin_esymm [CharZero E] :
    coefficientRing α T = Algebra.adjoin ℤ (subsetESymmIn ℚ α T '' Set.Icc 1 T.card) := by
  let ιK := (subsetField ℚ α T).val.toRingHom.toIntAlgHom
  apply Subalgebra.map_injective (f := ιK) ιK.injective
  rw [coefficientRing, AlgHom.map_adjoin, AlgHom.map_adjoin, ← Set.range_comp, Set.image_image]
  change Algebra.adjoin ℤ (Set.range (subsetPoly α T).coeff) =
    Algebra.adjoin ℤ (subsetESymm α T '' Set.Icc 1 T.card)
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff, subsetPoly_coeff_mem_iff]
    exact Algebra.subset_adjoin
  · rw [Algebra.adjoin_le_iff, ← subsetPoly_coeff_mem_iff]
    exact Algebra.subset_adjoin

end RootSubsetFields
