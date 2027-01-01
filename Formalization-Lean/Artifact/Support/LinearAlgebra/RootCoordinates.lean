import Artifact.Support.LinearAlgebra.SlotConjugation
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Div

/-! # Diagonal and off-diagonal operators in root coordinates -/

noncomputable section
namespace RSFBase

open Matrix Polynomial

variable {m : ℕ} {R F : Type*} [CommRing R] [Field F]

/-- Column j contains the coefficients of t^(j+1) reduced modulo f. -/
def mulXMatrix (m : ℕ) (f : R[X]) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => ((X ^ (j.val + 1) : R[X]) %ₘ f).coeff i.val

/-- Evaluation at the roots diagonalizes multiplication by the residue class of t. -/
theorem vandermonde_mulXMatrix (r : R →+* F) (f : R[X]) (hf : f.Monic)
    (hm : f.natDegree = m) (α : Fin m → F) (hα : ∀ i, f.eval₂ r (α i) = 0) :
    vandermonde α * (mulXMatrix m f).map r = diagonal α * vandermonde α := by
  have hd : f.degree ≤ (m : WithBot ℕ) := hm ▸ degree_le_natDegree
  ext i j
  rw [Matrix.mul_apply, diagonal_mul, vandermonde_apply, ← pow_succ']
  rw [← eval₂_X_pow r (α i), ← eval₂_modByMonic_eq_self_of_root (hα i),
    ← sum_modByMonic_coeff hf hd, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval₂_monomial, vandermonde_apply, mul_comm]
  rfl

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W X : Matrix ι ι F} {α : ι → F}

/-- Conjugation of a commutator with the coordinate variable multiplies
the (i,j) entry by αᵢ - αⱼ. The auxiliary matrix can be arbitrary. -/
theorem root_commutator_apply (hW : IsUnit W.det) (hX : W * X = diagonal α * W)
    (C : Matrix ι ι F) (i j : ι) :
    (W * (X * C - C * X) * W⁻¹) i j = (α i - α j) * (W * C * W⁻¹) i j := by
  have hm (P Q : Matrix ι ι F) :
      W * (P * Q) * W⁻¹ = (W * P * W⁻¹) * (W * Q * W⁻¹) := by
    rw [← Matrix.mul_assoc _ (W * Q), ← Matrix.mul_assoc _ W Q,
      nonsing_inv_mul_cancel_right _ _ hW, ← Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, hm, hm, hX, mul_nonsing_inv_cancel_right _ _ hW,
    Matrix.sub_apply, diagonal_mul, mul_diagonal, sub_mul, mul_comm (α j)]

theorem root_commutator_diag_zero (hW : IsUnit W.det) (hX : W * X = diagonal α * W)
    (C : Matrix ι ι F) (i : ι) :
    (W * (X * C - C * X) * W⁻¹) i i = 0 := by
  rw [root_commutator_apply hW hX, sub_self, zero_mul]

/-- The off-diagonal divided differences in root coordinates. -/
def dividedOffDiagonal (α : ι → F) (A : Matrix ι ι F) : Matrix ι ι F :=
  Matrix.of fun i j => if i = j then 0 else A i j / (α i - α j)

end

/-- A polynomial in X with coefficient vector z in increasing degree order. -/
def powerCombination (X : Matrix (Fin m) (Fin m) R) (z : Fin m → R) :
    Matrix (Fin m) (Fin m) R := ∑ a, z a • X ^ a.val

variable {α : Fin m → F} {X : Matrix (Fin m) (Fin m) F}

/-- The transformed diagonal entries are the Vandermonde evaluation of z. -/
theorem root_powerCombination (ha : Function.Injective α)
    (hX : vandermonde α * X = diagonal α * vandermonde α) (z : Fin m → F) :
    vandermonde α * powerCombination X z * (vandermonde α)⁻¹ =
      diagonal (vandermonde α *ᵥ z) := by
  have hW := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ha)
  have hp (n : ℕ) : vandermonde α * X ^ n * (vandermonde α)⁻¹ = diagonal (α ^ n) := by
    rw [show vandermonde α * X ^ n = diagonal α ^ n * vandermonde α from
        SemiconjBy.pow_right hX n, mul_nonsing_inv_cancel_right _ _ hW, diagonal_pow]
  simp only [powerCombination, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hp]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq, Pi.pow_apply,
      mulVec, dotProduct, vandermonde_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · simp [Matrix.sum_apply, diagonal_apply_ne _ h]

theorem root_powerCombination_isDiag (ha : Function.Injective α)
    (hX : vandermonde α * X = diagonal α * vandermonde α) (z : Fin m → F) :
    (vandermonde α * powerCombination X z * (vandermonde α)⁻¹).IsDiag := by
  rw [root_powerCombination ha hX]
  exact isDiag_diagonal _

/-- Without rounding, the commutator gives all off-diagonal entries and the
interpolated polynomial restores the diagonal, at any common scale. -/
theorem root_split_exact (ha : Function.Injective α)
    (hX : vandermonde α * X = diagonal α * vandermonde α)
    (L : Matrix (Fin m) (Fin m) F) (r : F) :
    let W := vandermonde α
    let A := W * L * W⁻¹
    let B := dividedOffDiagonal α A
    let d := W⁻¹ *ᵥ A.diag
    let C := r • (W⁻¹ * B * W)
    X * C - C * X + powerCombination X (r • d) = r • L := by
  intro W A B d C
  have hW : IsUnit W.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ha)
  have hC : W * C * W⁻¹ = r • B := by
    unfold C
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hW, mul_nonsing_inv_cancel_right _ _ hW]
  have hd : W *ᵥ (r • d) = r • A.diag := by
    unfold d
    rw [Matrix.mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hW, one_mulVec]
  have he : W * (X * C - C * X + powerCombination X (r • d)) * W⁻¹ = r • A := by
    rw [Matrix.mul_add, Matrix.add_mul, root_powerCombination ha hX, hd]
    ext i j
    rw [Matrix.add_apply, root_commutator_apply hW hX, hC]
    by_cases hij : i = j
    · subst j
      simp [Matrix.diag_apply]
    · rw [diagonal_apply_ne _ hij, add_zero, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul]
      have hne := sub_ne_zero.mpr (ha.ne hij)
      simp only [B, dividedOffDiagonal, Matrix.of_apply, hij, ↓reduceIte]
      rw [mul_left_comm, mul_div_cancel₀ _ hne]
  have hh := congrArg (fun P => W⁻¹ * (P * W)) he
  dsimp only [A] at hh
  rw [nonsing_inv_mul_cancel_right _ _ hW, nonsing_inv_mul_cancel_left _ _ hW,
    Matrix.smul_mul r (W * L * W⁻¹) W, nonsing_inv_mul_cancel_right _ _ hW,
    Matrix.mul_smul W⁻¹ r (W * L),
    nonsing_inv_mul_cancel_left _ _ hW] at hh
  exact hh

end RSFBase
