import Artifact.Support.LinearAlgebra.DifferenceBuffer
import Artifact.Support.Analysis.MonomialCoeff
import Artifact.Support.Analysis.AlternantCoeff

/-! # Reading the two sets of coordinates from the final coefficient buffers -/

noncomputable section
namespace RSFBase.DifferenceBuffer

open MvPolynomial Matrix Set

variable {k m : ℕ} {R : Type*} [CommRing R] (h : k ≤ m)

/-- Read the partition itself after undoing the Vandermonde factors. -/
def monomialIndex (J : powersetCard (Fin m) k) (i : Fin k) : Fin m :=
  ⟨((tupleSubsetEquiv h).symm J i).val, by
    have := ((tupleSubsetEquiv h).symm J i).isLt
    have hi := Fin.pos i
    omega⟩

theorem pack_monomialCombination (u : powersetCard (Fin m) k → R)
    (J : powersetCard (Fin m) k) :
    pack m (monomialCombination h u) (monomialIndex h J) = u J := by
  apply coeff_monomialCombination
  exact self_mem_exponentOrbit _

/-- Read the strictly increasing shifted exponent vector after multiplication. -/
theorem pack_alternantCombination (v : powersetCard (Fin m) k → R)
    (J : powersetCard (Fin m) k) :
    pack m (alternantCombination h v) (powersetCard.ofFinEmbEquiv.symm J) = v J :=
  coeff_alternantCombination_sorted h v J

/-- In either direction every desired coordinate is one cell of the active
array after the final pass. The initial contents of the other array are irrelevant. -/
theorem conversion_runs (u v : powersetCard (Fin m) k → R)
    (hpoly : (vandermonde (X : Fin k → MvPolynomial (Fin k) R)).det *
      monomialCombination h u = alternantCombination h v) (tmp : Box k m R) :
    let l := (vandermondePairs k).toList
    let A := pack m (monomialCombination h u)
    let B := pack m (alternantCombination h v)
    (∀ J, (l.foldr forwardStep (A, tmp)).1 (powersetCard.ofFinEmbEquiv.symm J) = v J) ∧
    (∀ J, (l.foldl backwardStep (B, tmp)).1 (monomialIndex h J) = u J) := by
  obtain ⟨_, hf, hb⟩ := vandermonde_runs h _ (degreeOf_monomialCombination_le h u) tmp
  rw [hpoly] at hf hb
  dsimp only
  rw [hf, hb]
  exact ⟨pack_alternantCombination h v, pack_monomialCombination h u⟩

end RSFBase.DifferenceBuffer
