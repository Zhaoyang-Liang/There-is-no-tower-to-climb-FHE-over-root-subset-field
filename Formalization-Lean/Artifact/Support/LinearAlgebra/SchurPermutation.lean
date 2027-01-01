import Artifact.Support.LinearAlgebra.SchurValue

/-! # Schur values are invariant under permutations of their arguments -/

namespace RSFBase
open Matrix

variable {k m : ℕ} {F : Type*} [Field F]

theorem schurValue_comp (a : RectTuple k m) (x : Fin k → F)
    (σ : Equiv.Perm (Fin k)) : schurValue a (x ∘ σ) = schurValue a x := by
  let M := Matrix.of fun i j : Fin k => x i ^ ((a j).val + j.val)
  change (M.submatrix σ id).det / ((vandermonde x).submatrix σ id).det =
    M.det / (vandermonde x).det
  rw [det_permute, det_permute, mul_div_mul_left]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end RSFBase
