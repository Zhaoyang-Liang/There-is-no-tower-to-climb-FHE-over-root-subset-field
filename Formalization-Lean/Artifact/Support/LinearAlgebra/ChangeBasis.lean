import Mathlib.LinearAlgebra.Matrix.Basis

/-! # Changing columns of a matrix of linear evaluations -/

namespace RSFBase
open Module

variable {R S M I J : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Fintype J] (b c : Basis J R M)

/-- The columns of the change-of-basis matrix express b in the coordinates of c.
The matrix is invertible over the original coefficient ring. -/
theorem changeBasis_isUnit [DecidableEq J] : IsUnit (c.toMatrix b) :=
  ⟨⟨c.toMatrix b, b.toMatrix c, c.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip c⟩, rfl⟩

/-- Evaluating each column of b equals evaluating c and multiplying on the
right by the change-of-basis matrix after extending scalars to S. -/
theorem evaluation_changeBasis [CommSemiring S] [Algebra R S] (f : I → M →ₗ[R] S) :
    (Matrix.of fun i j => f i (b j)) =
      (Matrix.of fun i j => f i (c j)) * (c.toMatrix b).map (algebraMap R S) := by
  ext i j
  rw [Matrix.mul_apply]
  simpa only [Matrix.of_apply, Matrix.map_apply, map_sum, map_smul, Algebra.smul_def, mul_comm]
    using (congrArg (f i) (c.sum_toMatrix_smul_self b j)).symm

end RSFBase
