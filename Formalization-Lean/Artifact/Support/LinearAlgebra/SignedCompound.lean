import Artifact.Support.LinearAlgebra.AdditiveCompound
import Artifact.Support.LinearAlgebra.Compound
import Artifact.Support.Combinatorics.SignedFrequency

/-! # Applying a compound to an alternating array of coefficients -/

noncomputable section
namespace RSFBase
open Set Matrix Polynomial

variable {m k : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluation on a tuple needs no distinctness hypothesis. The determinant encodes
both the sign of the order and the vanishing at repeated indices. The additive map
also allows a coefficient of a polynomial compound to be selected. -/
theorem signedFrequencyExtension_compound_map (A : Matrix (Fin m) (Fin m) S)
    (f : S →+ R) (d : powersetCard (Fin m) k → R) (ν : Fin k → Fin m) :
    signedFrequencyExtension (((compound k A).map f) *ᵥ d) ν =
      ∑ J, f (A.submatrix ν (frequencyTuple J)).det * d J := by
  let F := fun x : Fin k → Fin m => ∑ J, f (A.submatrix x (frequencyTuple J)).det * d J
  have hF (x : Fin k → Fin m) (σ : Equiv.Perm (Fin k)) :
      F (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) • F x := by
    unfold F
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    let M := A.submatrix x (frequencyTuple J)
    change f (M.submatrix σ id).det * d J = (Equiv.Perm.sign σ : ℤ) • (f M.det * d J)
    rw [Matrix.det_permute, ← zsmul_eq_mul, map_zsmul, smul_mul_assoc]
  have hz (x : Fin k → Fin m) (hx : ¬Function.Injective x) : F x = 0 := by
    obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hx
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [Matrix.det_zero_of_row_eq hij (by funext l; simp only [Matrix.submatrix_apply, he]),
      map_zero, zero_mul]
  have hvec : ((compound k A).map f) *ᵥ d = compressedProducts F 1 := by
    funext I
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, compound_entry,
      compressedProducts, Pi.one_apply, mul_one, F, frequencyTuple]
  rw [hvec, signedFrequencyExtension_compressedProducts F 1 hF hz (fun _ _ => rfl), mul_one]

/-- Expansion in the basis of signed identity minors. -/
theorem signedFrequencyExtension_eq_minor_sum (d : powersetCard (Fin m) k → R)
    (ν : Fin k → Fin m) :
    signedFrequencyExtension d ν =
      ∑ J, ((1 : Matrix (Fin m) (Fin m) R).submatrix ν (frequencyTuple J)).det * d J := by
  have h := signedFrequencyExtension_compound_map
    (1 : Matrix (Fin m) (Fin m) R) (AddMonoidHom.id R) d ν
  rw [compound_one, Matrix.map_one _ (map_zero _) rfl, Matrix.one_mulVec] at h
  exact h

/-- The additive compound has the same expansion with the linear coefficient
of each perturbed identity minor. -/
theorem signedFrequencyExtension_additiveCompound (A : Matrix (Fin m) (Fin m) R)
    (d : powersetCard (Fin m) k → R) (ν : Fin k → Fin m) :
    signedFrequencyExtension ((additiveCompound k A) *ᵥ d) ν =
      ∑ J, (((1 + (X : R[X]) • A.map C).submatrix ν (frequencyTuple J)).det.coeff 1) * d J :=
  signedFrequencyExtension_compound_map _ (lcoeff R 1).toAddMonoidHom d ν

end RSFBase
