import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.EquivFin

namespace RSFBase

/-- A finite set can be listed by an embedding with the canonical length,
without imposing a global ordering on its elements. -/
theorem exists_fin_enumeration {ι : Type*} (T : Finset ι) :
    ∃ t : Fin T.card ↪ ι, Finset.univ.map t = T := by
  classical
  refine ⟨T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact (T.equivFin.symm i).property
  · intro hx
    refine ⟨T.equivFin ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val (T.equivFin.symm_apply_apply ⟨x, hx⟩)

end RSFBase
