import Artifact.Support.HomomorphicEncryption.ResidueRounding
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Rounding in residues

The proof works for any two integral bases, including the monomial and
Schur bases. The matrix and its inverse are the actual basis changes.
-/

noncomputable section
namespace RSF
open Module Matrix RSFBase RSFBase.HomomorphicEncryption

variable {ι κ R : Type*} [CommRing R] [Fintype ι] [Fintype κ]
  {L L' P Q n d ℓ : ℕ} {B : ℝ}

/-- The residue test for Q = ℓL determines the exact jointly rounded component. -/
theorem rounding_in_residues (b : Basis ι ℤ R) (hL : 0 < L) (hP : 0 < P)
    (hL' : 0 < L') (hQ : 0 < Q) (he : Q = ℓ * L) (w E : κ → R) (z : R)
    (hb : ∀ i, |rowProjectionDifference b Q (P * L') w E i| ≤ B / 2)
    (hsep : ∀ i, (n : ℝ) * B <
      |2 * (scaledResidue n Q (b.repr (mergedResidue b ℓ Q (P * L') w E z) i) : ℝ) - Q|) :
    jointRounded b n L (P * L') z (basisCenter b (P * L') (rowSum w E)) =
      basisCenter b n (projectRow b n Q (mergedResidue b ℓ Q (P * L') w E z)) :=
  jointRounded_mergedResidue b hL (Nat.mul_pos hP hL') hQ he w E z hb hsep

/-- For Q = nd, reduction in the second basis recovers the required remainder
in the first. The success condition then gives the output directly in the second basis. -/
theorem rounding_in_residues_transformed [DecidableEq ι] (b s : Basis ι ℤ R)
    (hL : 0 < L) (hP : 0 < P) (hL' : 0 < L') (hn : 0 < n) (hd : Odd d)
    (he : Q = ℓ * L) (hQ : Q = n * d) (hcop : Nat.Coprime n d) (w E : κ → R) (z : R)
    (hb : ∀ i, |rowProjectionDifference b Q (P * L') w E i| ≤ B / 2) :
    let U := mergedResidue b ℓ Q (P * L') w E z
    let y := jointRounded b n L (P * L') z (basisCenter b (P * L') (rowSum w E))
    let M := s.toMatrix b
    let Z := (s.repr U : ι → ℤ)
    let r := recoverRemainder M d Z
    (∀ i, (n : ℝ) * B < |2 * (scaledResidue n Q (b.repr U i) : ℝ) - Q| ↔
      2 * |(r i : ℝ)| + B < d) ∧
    ((∀ i, 2 * |(r i : ℝ)| + B < d) →
      ∀ i, (s.repr y i : ZMod n) = (d : ZMod n)⁻¹ *
        ((Z i : ZMod n) - ((M *ᵥ r) i : ZMod n))) := by
  subst hQ
  intro U y M Z r
  have hM : IsUnit M := (isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (s.toMatrix_mul_toMatrix_flip b))
  have hZ : M *ᵥ b.repr U = Z := Basis.toMatrix_mulVec_repr b s U
  have ht (i : ι) : (n : ℝ) * B <
        |2 * (scaledResidue n (n * d) (b.repr U i) : ℝ) - ((n * d : ℕ) : ℝ)| ↔
      2 * |(r i : ℝ)| + B < d := by
    have h := transformed_residue_test_iff hM hn hd (b.repr U) B i
    rwa [hZ] at h
  refine ⟨ht, ?_⟩
  intro hr i
  have hy : y = basisCenter b n (projectRow b n (n * d) U) :=
    rounding_in_residues b hL hP hL' (Nat.mul_pos hn hd.pos) he w E z hb
      (fun j => (ht j).mpr (hr j))
  have hc (j : ι) : b.repr y j ≡ (b.repr U j).bdiv d [ZMOD (n : ℤ)] := by
    rw [hy, repr_basisCenter, repr_projectRow, round_scaled_eq_bdiv hn hd]
    exact centered_modEq _ _
  have hm := transformed_residue_rounding hM hcop hc i
  have hY : M *ᵥ b.repr y = s.repr y := Basis.toMatrix_mulVec_repr b s y
  rwa [hY, hZ] at hm

end RSF
