import Artifact.Article.Encoding.SlotArithmetic
import Artifact.Support.LinearAlgebra.AxisLayer
import Artifact.Support.LinearAlgebra.GridPacking

/-! # Locality of the packed axis layers in the angular numbering -/

namespace RSF
open RSFBase RSFBase.GridPacking RootSubsetFields Matrix Set
open scoped ComplexConjugate

variable {m k a b : ℕ} (hk : k ≤ m) (hin : a + (b + 1) = k) (hout : a + 1 + b = k)

/-- For the explicit normalized axis matrix, each pair of labels gives a
block supported on the diagonal and on single replacements. -/
theorem axisBlock_radius (A : Matrix (Fin m) (Fin m) ℂ)
    (r : Grid k (a + 1) b) (l : Grid k a (b + 1)) :
    MatrixRadiusLE replacementDistance 1 (block hk hin hout (axisLayer a b A) r l) :=
  block_radius hk hin hout _ (axisLayer_support a b A) r l

/-- Reversal is the actual conjugation on the numbered roots. The packed
blocks are local, and each of their two split parts is both local and
compatible with that same conjugation. -/
theorem trinomial_grid_packing (hm : 2 ≤ m) (hev : Even m)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    ∃ g : Fin m ≃ Roots (trinomial m),
      let v := j ∘ root (trinomial m) ∘ g
      let τ := subsetConjugation k (Fin.revPerm : Equiv.Perm (Fin m))
      (∀ i, conj (v i) = v i.rev ∧ sectorCenter m (v i) = indexedCenter i) ∧
      (∀ y : powersetCard (Fin m) k → ℂ,
        (∀ J, (((monomialMatrix hk v)⁻¹ *ᵥ y) J).im = 0) ↔ ConjVector τ y) ∧
      (Q hk hin)ᵀ * Q hk hin = 1 ∧ (Q hk hout)ᵀ * Q hk hout = 1 ∧
      ∀ (A : Matrix (Fin m) (Fin m) ℂ) (r : Grid k (a + 1) b) (l : Grid k a (b + 1)),
        let B := block hk hin hout (axisLayer a b A) r l
        MatrixRadiusLE replacementDistance 1 B ∧
        ConjMatrix τ (splitMatrixPlus τ B) ∧ ConjMatrix τ (splitMatrixMinus τ B) ∧
        MatrixRadiusLE replacementDistance 1 (splitMatrixPlus τ B) ∧
        MatrixRadiusLE replacementDistance 1 (splitMatrixMinus τ B) := by
  obtain ⟨g, hg⟩ := splittingFieldLabels hm hev j
  refine ⟨g, ?_⟩
  intro v τ
  have hv : Function.Injective v := j.injective.comp ((distinct (trinomial m)).comp g.injective)
  refine ⟨hg, fun y => monomialMatrix_inverse_real_iff hk hv (fun i => (hg i).1) y,
    transpose_Q_mul_Q hk hin, transpose_Q_mul_Q hk hout, ?_⟩
  intro A r l B
  exact ⟨axisBlock_radius hk hin hout A r l,
    split_block_local hk hin hout _ (axisLayer_support a b A) Fin.revPerm
      (fun i => Fin.rev_rev i) r l⟩

end RSF
