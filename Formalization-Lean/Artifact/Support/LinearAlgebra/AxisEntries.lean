import Mathlib.Tactic.Positivity
import Artifact.Support.LinearAlgebra.AxisLayer

/-! # Unique coordinates of an axis-layer row -/

namespace RSFBase
open Set Matrix

variable {m a b : ℕ}

theorem axisErase_injective (S : powersetCard (Fin m) (a + 1)) :
    Function.Injective (axisErase S) := by
  intro i j h
  apply Subtype.ext
  have he := congrArg Subtype.val h
  change S.val.erase i.val = S.val.erase j.val at he
  have hi : i.val ∉ S.val.erase j.val := he ▸ Finset.notMem_erase _ _
  exact by_contra fun hn => hi (Finset.mem_erase.mpr ⟨hn, i.property⟩)

theorem axisInsert_injective (S : powersetCard (Fin m) b) :
    Function.Injective (axisInsert S) := by
  intro i j h
  apply Subtype.ext
  have he := congrArg Subtype.val h
  change insert i.val S.val = insert j.val S.val at he
  have hi : i.val ∈ insert j.val S.val := he ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_insert.mp hi).resolve_right (Finset.mem_compl.mp i.property)

/-- A pair of marks determines a unique matrix entry with no cancellation. -/
theorem axisLayer_entry (a b : ℕ) (A : Matrix (Fin m) (Fin m) ℂ)
    (y : powersetCard (Fin m) (a + 1) × powersetCard (Fin m) b)
    (i : ↥y.1.val) (j : ↥y.2.valᶜ) :
    axisLayer a b A y (axisErase y.1 i, axisInsert y.2 j) =
      (-1 : ℂ) ^ (a - axisRank i.val y.1.val + axisRank j.val y.2.val) * A i.val j.val /
        (Real.sqrt ((a + 1 : ℝ) * (b + 1 : ℝ)) : ℂ) := by
  simp [axisLayer, (axisErase_injective _).eq_iff, (axisInsert_injective _).eq_iff,
    ite_and, Finset.sum_ite_irrel]

/-- For a matrix with no zero entries, every admissible pair of marks contributes
one distinct nonzero entry. In particular the general row bound is sharp. -/
theorem axisLayer_row_ncard_of_ne_zero (a b : ℕ) (A : Matrix (Fin m) (Fin m) ℂ)
    (hn : ∀ i j, A i j ≠ 0)
    (y : powersetCard (Fin m) (a + 1) × powersetCard (Fin m) b) :
    {x | axisLayer a b A y x ≠ 0}.ncard = (a + 1) * (m - b) := by
  let f := fun p : ↥y.1.val × ↥y.2.valᶜ => (axisErase y.1 p.1, axisInsert y.2 p.2)
  have hf : Function.Injective f := by
    intro p q he
    exact Prod.ext (axisErase_injective _ (congrArg Prod.fst he))
      (axisInsert_injective _ (congrArg Prod.snd he))
  have hr : {x | axisLayer a b A y x ≠ 0} = Set.range f := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, j, he⟩ := axisLayer_mem _ _ _ _ _ hx
      exact ⟨(i,j), he.symm⟩
    · rintro ⟨⟨i,j⟩, rfl⟩
      change axisLayer a b A y (axisErase y.1 i, axisInsert y.2 j) ≠ 0
      rw [axisLayer_entry]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hn _ _))
        (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [hr, Set.ncard_range_of_injective hf]
  simp [Nat.card_eq_fintype_card, Fintype.card_prod]

end RSFBase
