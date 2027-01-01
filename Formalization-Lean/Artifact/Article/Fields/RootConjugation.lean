import Artifact.Article.Fields.Fields
import Artifact.Article.Fields.RootLabels

/-! # Conjugation reverses the indices of the trinomial roots -/

namespace RSF

open RootSubsetFields
open scoped ComplexConjugate

/-- Reversal of the angular numbering gives the fixed-point-free conjugation on the roots. -/
theorem rootConjugation {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    ∃ c : Equiv.Perm (Roots (trinomial m)), Function.Involutive c ∧ (∀ i, c i ≠ i) ∧
      ∀ i, conj (j (root (trinomial m) i)) = j (root (trinomial m) (c i)) := by
  obtain ⟨g, hg⟩ := splittingFieldLabels hm hev j
  let c : Equiv.Perm (Roots (trinomial m)) := g.symm.trans (Fin.revPerm.trans g)
  have hc (i : Fin m) : c (g i) = g i.rev := by
    simp only [c, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, rfl⟩ := g.surjective x
    rw [hc, hc, Fin.rev_rev]
  · intro x
    obtain ⟨i, rfl⟩ := g.surjective x
    rw [hc]
    intro he
    have h := congrArg Fin.val (g.injective he)
    rw [Fin.val_rev] at h
    obtain ⟨k, hk⟩ := hev
    omega
  · intro x
    obtain ⟨i, rfl⟩ := g.surjective x
    rw [hc]
    exact (hg i).1

end RSF
