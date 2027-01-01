import Artifact.Support.LinearAlgebra.AdditiveCompound
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Newton's identity for the third exterior power

Apply Cauchy–Binet before taking coefficients. The first variation of the
compound at M in direction A M is the additive compound of A times the
compound of M, and analogously for right multiplication. Taking M = 1 + tA
and comparing the first two coefficients eliminates the quadratic term.
Everything takes place in polynomial rings, with no inverses of matrices.
-/

noncomputable section
namespace RSFBase
open Set Polynomial

variable {I R S : Type*} [Fintype I] [LinearOrder I] [CommRing R] [CommRing S]

/-- Base change commutes with taking minors. -/
theorem compound_map (k : ℕ) (A : Matrix I I R) (f : R →+* S) :
    compound k (A.map f) = (compound k A).map f := by
  ext s t : 1
  rw [Matrix.map_apply, compound_entry, compound_entry, RingHom.map_det,
    RingHom.mapMatrix_apply, Matrix.submatrix_map]

/-- Base change also commutes with taking the linear term. -/
theorem additiveCompound_map (k : ℕ) (A : Matrix I I R) (f : R →+* S) :
    additiveCompound k (A.map f) = (additiveCompound k A).map f := by
  have hp : compoundPolynomial k (A.map f) =
      (compoundPolynomial k A).map (Polynomial.mapRingHom f) := by
    rw [compoundPolynomial, compoundPolynomial, ← compound_map]
    congr 1
    ext i j : 1
    simp [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, apply_ite]
  ext s t : 1
  rw [additiveCompound, additiveCompound, hp, Matrix.map_apply, Matrix.map_apply,
    Matrix.map_apply, Matrix.map_apply]
  exact Polynomial.coeff_map f _

variable {J : Type*} [Fintype J]

private def matrixCoeff (n : ℕ) (A : Matrix J J R[X]) : Matrix J J R :=
  A.map (fun p => p.coeff n)

private theorem matrixCoeff_mul_C (n : ℕ) (A : Matrix J J R[X]) (B : Matrix J J R) :
    matrixCoeff n (A * B.map C) = matrixCoeff n A * B := by
  ext s t : 1
  simp only [matrixCoeff, Matrix.mul_apply, Matrix.map_apply, finsetSum_coeff, coeff_mul_C]

private theorem matrixCoeff_C_mul (n : ℕ) (A : Matrix J J R) (B : Matrix J J R[X]) :
    matrixCoeff n (A.map C * B) = A * matrixCoeff n B := by
  ext s t : 1
  simp only [matrixCoeff, Matrix.mul_apply, Matrix.map_apply, finsetSum_coeff, coeff_C_mul]

private def path (A B : Matrix I I R) : Matrix I I R[X] :=
  A.map C + (X : R[X]) • B.map C

/-- The coefficient of s in the third compound of A + sB. -/
private def variation (A B : Matrix I I R) :
    Matrix (powersetCard I 3) (powersetCard I 3) R :=
  matrixCoeff 1 (compound 3 (path A B))

private def quadratic (A B : Matrix I I R) :
    Matrix (powersetCard I 3) (powersetCard I 3) R :=
  matrixCoeff 2 (compound 3 (path A B))

private theorem variation_one (A : Matrix I I R) :
    variation 1 A = additiveCompound 3 A := by
  rw [variation, path, Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

private theorem variation_left (A B : Matrix I I R) :
    variation B (A * B) = additiveCompound 3 A * compound 3 B := by
  have he : path B (A * B) = (1 + (X : R[X]) • A.map C) * B.map C := by
    rw [path, Matrix.map_mul, add_mul, one_mul, Matrix.smul_mul]
  rw [variation, he, compound_mul, compound_map, matrixCoeff_mul_C]
  rfl

private theorem variation_right (A B : Matrix I I R) :
    variation B (B * A) = compound 3 B * additiveCompound 3 A := by
  have he : path B (B * A) = B.map C * (1 + (X : R[X]) • A.map C) := by
    rw [path, Matrix.map_mul, mul_add, mul_one, Matrix.mul_smul]
  rw [variation, he, compound_mul, compound_map, matrixCoeff_C_mul]
  rfl

private theorem mul_coeff_0 (p q : R[X]) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide]
  simp

private theorem mul_coeff_1 (p q : R[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
  simp

private theorem mul_coeff_2 (p q : R[X]) :
    (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 + (p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0) := by
  rw [coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp

private theorem lin_coeff_0 (a b : R) : (C a + X * C b).coeff 0 = a := by
  simp

private theorem lin_coeff_1 (a b : R) : (C a + X * C b).coeff 1 = b := by
  simp

private theorem lin_coeff_2 (a b : R) : (C a + X * C b).coeff 2 = 0 := by
  simp

/-- For each cubic monomial, taking the coefficient linear in both
parameters gives two copies of the quadratic term and one variation. -/
private theorem variation_linear (M A B : Matrix I I R) :
    matrixCoeff 1 (variation (path M A) (path A B)) =
      (2 : ℕ) • quadratic M A + variation M B := by
  ext s t : 1
  simp only [variation, quadratic, matrixCoeff, path, compound_entry, Matrix.det_fin_three,
    Matrix.submatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp only [↓lin_coeff_0, ↓lin_coeff_1, ↓lin_coeff_2, coeff_add, coeff_sub,
    mul_coeff_0, mul_coeff_1, mul_coeff_2, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Compare the coefficients of t²s and ts. The terms involving both
A and B cancel, leaving the cubic term and a first variation. -/
private theorem variation_quadratic (M A B D : Matrix I I R) :
    matrixCoeff 2 (variation (path M A) (path A B)) + variation M D =
      (3 : ℕ) • compound 3 A + matrixCoeff 1 (variation (path M A) (path B D)) := by
  ext s t : 1
  simp only [variation, matrixCoeff, path, compound_entry, Matrix.det_fin_three,
    Matrix.submatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp only [↓lin_coeff_0, ↓lin_coeff_1, ↓lin_coeff_2, coeff_add, coeff_sub,
    mul_coeff_0, mul_coeff_1, mul_coeff_2, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Newton's identity on triples, with all denominators cleared. This version
holds over every commutative coefficient ring, including characteristics 2 and 3. -/
theorem compound_three_newton (A : Matrix I I R) :
    (6 : ℕ) • compound 3 A =
      (additiveCompound 3 A) ^ 3 -
        (3 : ℕ) • (additiveCompound 3 A * additiveCompound 3 (A ^ 2)) +
        (2 : ℕ) • additiveCompound 3 (A ^ 3) := by
  let P₁ := additiveCompound 3 A
  let P₂ := additiveCompound 3 (A ^ 2)
  let P₃ := additiveCompound 3 (A ^ 3)
  let G₂ := quadratic 1 A
  have hP₁ : matrixCoeff 1 (compound 3 (path 1 A)) = P₁ := variation_one A
  have hL : variation (path 1 A) (path A (A ^ 2)) =
      P₁.map C * compound 3 (path 1 A) := by
    have he : path A (A ^ 2) = A.map C * path 1 A := by
      rw [path, path, pow_two, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _),
        mul_add, mul_one, Matrix.mul_smul]
    rw [he, variation_left, additiveCompound_map]
  have hR : variation (path 1 A) (path (A ^ 2) (A ^ 3)) =
      compound 3 (path 1 A) * P₂.map C := by
    have he : path (A ^ 2) (A ^ 3) = path 1 A * (A ^ 2).map C := by
      rw [path, path, pow_succ' A 2, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _),
        add_mul, one_mul, Matrix.smul_mul]
    rw [he, variation_right, additiveCompound_map]
  -- The two coefficient equations are the first two Newton recurrences.
  have h₁ : P₁ * P₁ = (2 : ℕ) • G₂ + P₂ := by
    have ht := variation_linear 1 A (A ^ 2)
    rw [hL, matrixCoeff_C_mul, hP₁, variation_one] at ht
    exact ht
  have h₂ : P₁ * G₂ + P₃ = (3 : ℕ) • compound 3 A + P₁ * P₂ := by
    have ht := variation_quadratic 1 A (A ^ 2) (A ^ 3)
    rw [hL, hR, matrixCoeff_C_mul, matrixCoeff_mul_C, hP₁, variation_one] at ht
    exact ht
  change (6 : ℕ) • compound 3 A = P₁ ^ 3 - (3 : ℕ) • (P₁ * P₂) + (2 : ℕ) • P₃
  calc
    _ = (2 : ℕ) • ((3 : ℕ) • compound 3 A + P₁ * P₂) - (2 : ℕ) • (P₁ * P₂) := by
      noncomm_ring
    _ = P₁ * ((2 : ℕ) • G₂ + P₂) - (3 : ℕ) • (P₁ * P₂) + (2 : ℕ) • P₃ := by
      rw [← h₂]
      noncomm_ring
    _ = _ := by
      rw [← h₁]
      noncomm_ring

end RSFBase
