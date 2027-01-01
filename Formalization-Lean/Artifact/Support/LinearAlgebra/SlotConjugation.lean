import Artifact.Support.LinearAlgebra.CompoundNewton

/-! # Intertwining identities for additive compounds and diagonal weights -/

namespace RSFBase

open Matrix Polynomial

variable {I F : Type*} [Fintype I]

/-- Left and right powers multiply a transformed entry by the respective
powers of its row and column labels. -/
theorem intertwine_pow_sandwich [DecidableEq I] [CommSemiring F]
    {W X M A : Matrix I I F} {α : I → F}
    (hX : W * X = diagonal α * W) (hM : W * M = A * W) (a b : ℕ) :
    W * (X ^ a * M * X ^ b) =
      (diagonal (fun i => α i ^ a) * A * diagonal (fun j => α j ^ b)) * W := by
  have hp (n : ℕ) : W * X ^ n = diagonal (fun i => α i ^ n) * W := by
    rw [show W * X ^ n = diagonal α ^ n * W from SemiconjBy.pow_right hX n, diagonal_pow]
    rfl
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.mul_assoc _ W M, hM,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ W _, hp]
  simp only [Matrix.mul_assoc]

section

variable [LinearOrder I] [CommRing F]

/-- Intertwining commutes with the first variation of every compound matrix.
No invertibility assumption is needed. -/
theorem additiveCompound_intertwine (k : ℕ) {W L A : Matrix I I F}
    (hL : W * L = A * W) :
    compound k W * additiveCompound k L = additiveCompound k A * compound k W := by
  have h : W.map C * (1 + (X : F[X]) • L.map C) =
      (1 + (X : F[X]) • A.map C) * W.map C := by
    rw [mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, hL]
  have he := congrArg (compound k) h
  rw [compound_mul, compound_mul, compound_map k W] at he
  ext s t : 1
  have hc := congrArg (fun M => (M s t).coeff 1) he
  simpa only [additiveCompound, compoundPolynomial, Matrix.mul_apply, Matrix.map_apply,
    finsetSum_coeff, coeff_C_mul, coeff_mul_C] using hc

end

/-- If a scaled evaluation matrix has compound E S with E diagonal, then
the additive compound in S-coordinates is conjugated by these row factors. -/
theorem additiveCompound_slot [LinearOrder I] [Field F] {k : ℕ}
    {W L A : Matrix I I F} {δ : Set.powersetCard I k → F}
    {S : Matrix (Set.powersetCard I k) (Set.powersetCard I k) F} {c : F}
    (hL : W * L = A * W) (hS : diagonal δ * S = compound k (c • W)) (hδ : ∀ T, δ T ≠ 0) :
    S * additiveCompound k L =
      diagonal (fun T => (δ T)⁻¹) * additiveCompound k A * diagonal δ * S := by
  have h : (c • W) * L = A * (c • W) := by rw [Matrix.smul_mul, Matrix.mul_smul, hL]
  have he := additiveCompound_intertwine k h
  rw [← hS] at he
  have hd : diagonal (fun T => (δ T)⁻¹) * diagonal δ = 1 := by
    rw [diagonal_mul_diagonal]
    simp [hδ]
  calc
    _ = diagonal (fun T => (δ T)⁻¹) * (diagonal δ * S * additiveCompound k L) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, one_mul]
    _ = _ := by rw [he]; simp only [Matrix.mul_assoc]

end RSFBase
