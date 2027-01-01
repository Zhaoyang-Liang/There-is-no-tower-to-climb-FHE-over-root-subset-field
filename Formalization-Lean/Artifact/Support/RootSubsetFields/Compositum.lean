import Artifact.Support.RootSubsetFields.Fields
import Mathlib.FieldTheory.Relrank
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-! # Degrees of composita and orbits of stabilizers -/

noncomputable section

open IntermediateField
open scoped Pointwise

namespace RSFBase

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The relative degree [KL : K], using the canonical inclusions into E. -/
def compositumDegree (K L : IntermediateField F E) : ℕ :=
  K.relfinrank (K ⊔ L)

theorem finrank_mul_compositumDegree (K L : IntermediateField F E) :
    Module.finrank F K * compositumDegree K L = Module.finrank F ↥(K ⊔ L) :=
  IntermediateField.finrank_bot_mul_relfinrank le_sup_left

/-- Changing the common ambient field through an embedding preserves [KL : K]. -/
theorem compositumDegree_map {E' : Type*} [Field E'] [Algebra F E']
    (K L : IntermediateField F E) (j : E →ₐ[F] E') :
    compositumDegree (K.map j) (L.map j) = compositumDegree K L := by
  rw [compositumDegree, compositumDegree, ← IntermediateField.map_sup,
    IntermediateField.relfinrank_map_map]

/-- For finite Galois ambient fields, [KL : K] is the relative index of
the pointwise stabilizer of L in the pointwise stabilizer of K. -/
theorem compositumDegree_eq_relIndex [FiniteDimensional F E] [IsGalois F E]
    (K L : IntermediateField F E) :
    compositumDegree K L = L.fixingSubgroup.relIndex K.fixingSubgroup := by
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := F) (M := K))
  rw [finrank_mul_compositumDegree, IntermediateField.finrank_eq_fixingSubgroup_index E,
    IntermediateField.finrank_eq_fixingSubgroup_index E, fixingSubgroup_sup,
    ← Subgroup.inf_relIndex_left, Nat.mul_comm,
    Subgroup.relIndex_mul_index inf_le_left]

/-- Relative indices of setwise stabilizers count the orbit of one finite
subset under the stabilizer of the other. -/
theorem stabilizer_relIndex_eq_ncard_orbit {ι : Type*} [DecidableEq ι] (T U : Finset ι) :
    (MulAction.stabilizer (Equiv.Perm ι) (U : Set ι)).relIndex
      (MulAction.stabilizer (Equiv.Perm ι) (T : Set ι)) =
      (MulAction.orbit (MulAction.stabilizer (Equiv.Perm ι) (T : Set ι)) U).ncard := by
  let H := MulAction.stabilizer (Equiv.Perm ι) (T : Set ι)
  have hs : (MulAction.stabilizer (Equiv.Perm ι) (U : Set ι)).subgroupOf H =
      MulAction.stabilizer H U := by
    ext σ
    rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
      Subgroup.smul_def, ← Finset.coe_injective.eq_iff, Finset.coe_smul_finset]
  rw [Subgroup.relIndex, hs, MulAction.index_stabilizer]

end RSFBase

namespace RootSubsetFields

open RSFBase

variable {ι F E : Type*} [DecidableEq ι] [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    {α : ι → E} (ρ : (E ≃ₐ[F] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[F] E) i, σ (α i) = α (ρ σ i))

include hact in
/-- The degree of a compositum of two root-subset fields over the first
is the size of the orbit of the second subset under the stabilizer of the first. -/
theorem compositumDegree_eq_orbit (hinj : Function.Injective α)
    (hfull : Function.Surjective ρ) (T U : Finset ι) :
    compositumDegree (subsetField F α T) (subsetField F α U) =
      (MulAction.orbit (MulAction.stabilizer (Equiv.Perm ι) (T : Set ι)) U).ncard := by
  rw [compositumDegree_eq_relIndex, fixingSubgroup_eq ρ hact hinj, fixingSubgroup_eq ρ hact hinj,
    rootStabilizer, rootStabilizer, Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective hfull, stabilizer_relIndex_eq_ncard_orbit]

end RootSubsetFields
