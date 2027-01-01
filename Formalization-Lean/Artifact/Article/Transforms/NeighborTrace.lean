import Artifact.Article.Orders.AdjacentOrder
import Artifact.Support.RootSubsetFields.FullNeighborTrace

/-! # L11. Root substitution and trace -/

namespace RSF
open Polynomial RootSubsetFields
open scoped Classical

/-- One ring homomorphism realizes all single replacements, and its
weighted evaluations sum to the corresponding embedded relative trace. -/
theorem rootSubstitution_trace {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 0 < T.card) (hlt : T.card < m)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    HasNeighborTrace (root (trinomial m)) T (intTrinomial m) j := by
  let p := trinomial m
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hk
  have hcompl : 0 < Tᶜ.card := by
    rw [Finset.card_compl, ← Nat.card_eq_fintype_card, root_count hm]
    exact Nat.sub_pos_of_lt hlt
  obtain ⟨l, hl⟩ := Finset.card_pos.mp hcompl
  exact neighborTrace_of_full_action (action p) (acts p) (distinct p)
    (trinomial_full_action hm hev) (intTrinomial_all_roots hm) hi (Finset.mem_compl.mp hl) j

end RSF
