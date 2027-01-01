import Artifact.Article.Certificates.RowCover
import Artifact.Article.Certificates.RowWitness64
import Artifact.Article.Certificates.RowWitness74

/-! # Strict real-input Schur bound for every triple at both experimental sizes -/

namespace RSF
open RSFBase RowCheck

/-- The factor 0.816 is the exact rational number 102/125. Neither the
ordering of the roots nor the choice of a representative matters. -/
theorem schur_real_strict {m : ℕ} (h : 3 ≤ m) (hm : m = 64 ∨ m = 74)
    {v : Fin m → ℂ} (hv : Function.Injective v) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (T : Set.powersetCard (Fin m) 3) :
    let s := schurMatrix h v T
    ‖realRowOperator s‖ < 102 / 125 * Real.sqrt (∑ U, ‖s U‖ ^ 2) := by
  rcases hm with rfl | rfl
  · exact checked_schur_rows h (by decide) roots64 pairs64 special64 hv hr T
  · exact checked_schur_rows h le_rfl roots74 pairs74 special74 hv hr T

theorem schur_real_strict_roots {m : ℕ} (h : 3 ≤ m) (hm : m = 64 ∨ m = 74)
    (e : Fin m ≃ ComplexRoots m) (T : Set.powersetCard (Fin m) 3) :
    let s := schurMatrix h (fun i => (e i).val) T
    ‖realRowOperator s‖ < 102 / 125 * Real.sqrt (∑ U, ‖s U‖ ^ 2) :=
  schur_real_strict h hm (Subtype.val_injective.comp e.injective)
    (fun i => complexRoot_equation (e i)) T

end RSF
