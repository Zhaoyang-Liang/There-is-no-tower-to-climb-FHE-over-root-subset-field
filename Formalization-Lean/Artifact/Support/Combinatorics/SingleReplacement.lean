import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-! # Families of k-subsets closed under single replacements -/

namespace RSFBase

open scoped Pointwise
open Equiv

variable {ι : Type*} [DecidableEq ι] {k : ℕ}

/-- Swapping a member with a nonmember implements a single replacement. -/
def ClosedUnderReplacement (A : Set (Set.powersetCard ι k)) : Prop :=
  ∀ T ∈ A, ∀ i ∈ T.val, ∀ j ∉ T.val, swap i j • T ∈ A

/-- A nonempty family closed under single replacements contains every k-subset. -/
theorem eq_univ_iff_replacement [Finite ι] (A : Set (Set.powersetCard ι k))
    (hne : A.Nonempty) : A = Set.univ ↔ ClosedUnderReplacement A := by
  constructor
  · rintro rfl _ _ _ _ _ _
    exact Set.mem_univ _
  intro h
  have stable (T : Set.powersetCard ι k) (ht : T ∈ A) (i j : ι) : swap i j • T ∈ A := by
    by_cases hs : i ∈ T.val ↔ j ∈ T.val
    · have hf : swap i j ∈ MulAction.stabilizer (Perm ι) T := by
        rw [Set.powersetCard.stabilizer_coe, Equiv.swap_mem_stabilizer]
        exact hs
      rwa [MulAction.mem_stabilizer_iff.mp hf]
    by_cases hi : i ∈ T.val
    · exact h T ht i hi j (fun hj => hs (iff_of_true hi hj))
    · rw [swap_comm]
      exact h T ht j (by tauto) i hi
  obtain ⟨T, ht⟩ := hne
  let _ : MulAction.IsPretransitive (Perm ι) (Set.powersetCard ι k) :=
    Set.powersetCard.isPretransitive
  apply Set.eq_univ_of_forall
  intro U
  obtain ⟨π, rfl⟩ := MulAction.exists_smul_eq (Perm ι) T U
  induction π using Perm.swap_induction_on with
  | one => simpa using ht
  | swap_mul π i j _ ih =>
    rw [mul_smul]
    exact stable _ ih i j

end RSFBase
