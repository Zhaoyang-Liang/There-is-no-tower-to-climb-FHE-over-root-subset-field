import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.NumberTheory.NumberField.Basic

/-! # The discriminant of an order from its embedding matrix -/

noncomputable section
namespace RSFBase
open Module Matrix
open scoped nonZeroDivisors

/-- The discriminant of a finite free integral subalgebra of a number field
with full fraction field is the squared determinant of its embedding matrix.
Here rows are embeddings and columns are basis elements. -/
theorem order_discr_eq_sq_det {I K E : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] [FiniteDimensional ℚ K] [Field E] [CharZero E] [IsAlgClosed E]
    (A : Subalgebra ℤ K) [IsFractionRing A K]
    (b : Basis I ℤ A) (e : I ≃ (K →ₐ[ℚ] E)) :
    algebraMap ℤ E (Algebra.discr ℤ b) =
      (Matrix.of fun i j => e i (b j).val).det ^ 2 := by
  let _ : Module.Finite ℤ A := Module.Finite.of_basis b
  have hd := Algebra.discr_localizationLocalization (Rₘ := ℚ) ℤ ℤ⁰ K b
  have he := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ E
    (b.localizationLocalization ℚ ℤ⁰ K) e
  rw [hd, ← IsScalarTower.algebraMap_apply ℤ ℚ E, ← Matrix.det_transpose] at he
  rw [he]
  congr 2
  ext i j
  simp [Algebra.embeddingsMatrixReindex, Basis.localizationLocalization_apply]

/-- A change of indexing type between two integral bases also preserves
the discriminant. -/
theorem int_discr_eq_of_basis {A I J : Type*} [CommRing A] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (b : Basis I ℤ A) (c : Basis J ℤ A) :
    Algebra.discr ℤ b = Algebra.discr ℤ c := by
  rw [Algebra.discr_eq_discr A b (c.reindex (c.indexEquiv b)), Basis.coe_reindex,
    Algebra.discr_reindex]

end RSFBase
