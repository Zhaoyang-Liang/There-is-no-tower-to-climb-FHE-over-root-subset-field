import Artifact.Article.Fields.RootLocations
import Artifact.Support.RootSubsetFields.Rational

/-! # Transport the complex numbering to any chosen embedding of the splitting field -/

namespace RSF
open RootSubsetFields
open scoped ComplexConjugate

theorem splittingFieldLabels {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    ∃ g : Fin m ≃ Roots (trinomial m), ∀ i,
      let z := j (root (trinomial m) (g i))
      conj z = j (root (trinomial m) (g i.rev)) ∧ sectorCenter m z = indexedCenter i := by
  obtain ⟨f, hf⟩ := rootLocations hm hev
  let b := rootsEquivVia (trinomial m) j
  let g := f.trans b.symm
  have h (i : Fin m) : j (root (trinomial m) (g i)) = (f i).val :=
    congrArg Subtype.val (b.apply_symm_apply (f i))
  refine ⟨g, fun i => ?_⟩
  dsimp only
  rw [h, h]
  refine ⟨(hf i).2.1, ?_⟩
  exact mul_right_cancel₀ (Complex.exp_ne_zero _)
    ((root_exp_sector m (f i).val).symm.trans (hf i).2.2.1)

end RSF
