import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-! # Real and imaginary blocks for an evaluation matrix with conjugate rows -/

noncomputable section
namespace RSFBase

open Matrix
open scoped ComplexConjugate

theorem vandermonde_conj_rows {m : ℕ} {α : Fin m → ℂ} (c : Equiv.Perm (Fin m))
    (hc : ∀ i, conj (α i) = α (c i)) (i j : Fin m) :
    conj (vandermonde α i j) = vandermonde α (c i) j := by
  rw [vandermonde_apply, vandermonde_apply, map_pow, hc]

variable {I : Type*} [Fintype I] [DecidableEq I] {W : Matrix I I ℂ}
    (hW : IsUnit W.det) (c : Equiv.Perm I) (hc : ∀ i j, conj (W i j) = W (c i) j)
    (M : Matrix I I ℂ)

include hW hc

/-- Entrywise conjugation in coefficient coordinates becomes simultaneous
permutation of rows and columns followed by conjugation in root coordinates. -/
theorem root_change_conj (i j : I) :
    (W * M.map (starRingEnd ℂ) * W⁻¹) i j = conj ((W * M * W⁻¹) (c i) (c j)) := by
  let A := W * M * W⁻¹
  have hA : W * M = A * W := (nonsing_inv_mul_cancel_right _ _ hW).symm
  have hc' (a b : I) : conj (W (c a) b) = W a b := by rw [← hc, starRingEnd_self_apply]
  have he : W * M.map (starRingEnd ℂ) = (A.submatrix c c).map (starRingEnd ℂ) * W := by
    ext a b : 1
    calc
      _ = conj ((W * M) (c a) b) := by
        simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, hc']
      _ = conj ((A * W) (c a) b) := by rw [hA]
      _ = _ := by
        rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]
        exact (Equiv.sum_comp c (fun l => conj (A (c a) l * W l b))).symm.trans
          (Finset.sum_congr rfl fun l _ => by rw [map_mul, hc']; rfl)
  rw [he, mul_nonsing_inv_cancel_right _ _ hW]
  rfl

/-- A real coefficient matrix respects simultaneous conjugation of root coordinates. -/
theorem root_change_real (hr : ∀ i j, conj (M i j) = M i j) (i j : I) :
    conj ((W * M * W⁻¹) i j) = (W * M * W⁻¹) (c i) (c j) := by
  have he : M.map (starRingEnd ℂ) = M := Matrix.ext hr
  have h := root_change_conj hW c hc M i j
  rw [he] at h
  rw [h, starRingEnd_self_apply]

/-- Zeros common to a pair of conjugate positions survive both projections. -/
theorem root_parts_zero {i j : I} (hz : (W * M * W⁻¹) i j = 0)
    (hz' : (W * M * W⁻¹) (c i) (c j) = 0) :
    (W * M.map (fun z => (z.re : ℂ)) * W⁻¹) i j = 0 ∧
    (W * M.map (fun z => (z.im : ℂ)) * W⁻¹) i j = 0 := by
  have hr : M.map (fun z => (z.re : ℂ)) = (2 : ℂ)⁻¹ • (M + M.map (starRingEnd ℂ)) := by
    ext a b : 1
    rw [Matrix.map_apply, Complex.re_eq_add_conj, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.map_apply, div_eq_inv_mul]
  have hi : M.map (fun z => (z.im : ℂ)) = (2 * Complex.I)⁻¹ • (M - M.map (starRingEnd ℂ)) := by
    ext a b : 1
    rw [Matrix.map_apply, Complex.im_eq_sub_conj, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.map_apply, div_eq_inv_mul]
  rw [hr, hi]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, root_change_conj hW c hc,
    hz, hz', map_zero, add_zero, sub_zero, smul_zero, and_self]

theorem root_parts_diag_zero (hz : ∀ i, (W * M * W⁻¹) i i = 0) :
    (∀ i, (W * M.map (fun z => (z.re : ℂ)) * W⁻¹) i i = 0) ∧
    (∀ i, (W * M.map (fun z => (z.im : ℂ)) * W⁻¹) i i = 0) :=
  ⟨fun i => (root_parts_zero hW c hc M (hz i) (hz (c i))).1,
    fun i => (root_parts_zero hW c hc M (hz i) (hz (c i))).2⟩

theorem root_parts_isDiag (hz : (W * M * W⁻¹).IsDiag) :
    (W * M.map (fun z => (z.re : ℂ)) * W⁻¹).IsDiag ∧
    (W * M.map (fun z => (z.im : ℂ)) * W⁻¹).IsDiag :=
  ⟨fun _ _ h => (root_parts_zero hW c hc M (hz h) (hz (c.injective.ne h))).1,
    fun _ _ h => (root_parts_zero hW c hc M (hz h) (hz (c.injective.ne h))).2⟩

end RSFBase
