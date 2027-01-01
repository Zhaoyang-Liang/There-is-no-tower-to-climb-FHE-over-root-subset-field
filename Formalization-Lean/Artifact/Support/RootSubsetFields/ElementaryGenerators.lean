import Artifact.Support.RootSubsetFields.Elementary

/-! # Elementary symmetric coordinates of the coefficient ring -/

noncomputable section
namespace RootSubsetFields

variable {ι E : Type*} [Field E] [CharZero E] (α : ι → E) (T : Finset ι)

/-- The k elementary symmetric generators, indexed from 0 to k-1. -/
def coefficientESymm (i : Fin T.card) : coefficientRing α T :=
  ⟨subsetESymmIn ℚ α T (i.val + 1), by
    rw [coefficientRing_eq_adjoin_esymm]
    exact Algebra.subset_adjoin ⟨_, ⟨Nat.succ_pos _, i.isLt⟩, rfl⟩⟩

theorem coefficientESymm_val (i : Fin T.card) :
    (coefficientESymm α T i).val = subsetESymmIn ℚ α T (i.val + 1) := rfl

/-- The elementary symmetric coordinates generate the coefficient ring as a
unital integer algebra. -/
theorem adjoin_coefficientESymm_eq_top :
    Algebra.adjoin ℤ (Set.range (coefficientESymm α T)) = ⊤ := by
  apply Subalgebra.map_injective (f := (coefficientRing α T).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, Subalgebra.range_val]
  have hr : Set.range ((coefficientRing α T).val ∘ coefficientESymm α T) =
      subsetESymmIn ℚ α T '' Set.Icc 1 T.card := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val + 1, ⟨Nat.succ_pos _, i.isLt⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hj'⟩, rfl⟩
      refine ⟨⟨j - 1, by omega⟩, ?_⟩
      change subsetESymmIn ℚ α T (j - 1 + 1) = _
      rw [Nat.sub_add_cancel hj]
  rw [hr]
  exact (coefficientRing_eq_adjoin_esymm α T).symm

/-- The same coordinates generate every surjective image. -/
theorem adjoin_map_coefficientESymm_eq_top {B : Type*} [CommRing B]
    (q : coefficientRing α T →ₐ[ℤ] B) (hq : Function.Surjective q) :
    Algebra.adjoin ℤ (Set.range (q ∘ coefficientESymm α T)) = ⊤ := by
  rw [Set.range_comp, ← AlgHom.map_adjoin, adjoin_coefficientESymm_eq_top,
    Algebra.map_top, AlgHom.range_eq_top]
  exact hq

end RootSubsetFields
