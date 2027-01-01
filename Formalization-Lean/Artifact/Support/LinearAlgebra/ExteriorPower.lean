import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

open Set Module
namespace RSFBase

/-- An entry of the exterior power of a linear map is the corresponding minor of its matrix. -/
theorem exteriorPower_toMatrix_apply
    {R M N I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [LinearOrder I] [LinearOrder J]
    [Fintype I] [Fintype J]
    (n : ℕ) (b : Basis I R M) (c : Basis J R N) (f : M →ₗ[R] N)
    (s : powersetCard J n) (t : powersetCard I n) :
    LinearMap.toMatrix (b.exteriorPower n) (c.exteriorPower n)
      (exteriorPower.map n f) s t =
      ((LinearMap.toMatrix b c f).submatrix (powersetCard.ofFinEmbEquiv.symm s)
        (powersetCard.ofFinEmbEquiv.symm t)).det := by
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.basis_repr_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply, Matrix.submatrix_apply,
    Basis.coord_apply, LinearMap.toMatrix_apply]

/-- Cauchy–Binet for arbitrary minors of a product of rectangular matrices. -/
theorem det_submatrix_mul_eq_sum
    {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K]
    {n : ℕ} (A : Matrix K J R) (B : Matrix J I R)
    (s : powersetCard K n) (t : powersetCard I n) :
    ((A * B).submatrix (powersetCard.ofFinEmbEquiv.symm s)
        (powersetCard.ofFinEmbEquiv.symm t)).det =
      ∑ u : powersetCard J n,
        (A.submatrix (powersetCard.ofFinEmbEquiv.symm s)
          (powersetCard.ofFinEmbEquiv.symm u)).det *
        (B.submatrix (powersetCard.ofFinEmbEquiv.symm u)
          (powersetCard.ofFinEmbEquiv.symm t)).det := by
  let b := Pi.basisFun R I
  let c := Pi.basisFun R J
  let d := Pi.basisFun R K
  obtain ⟨f, rfl⟩ := (LinearMap.toMatrix c d).surjective A
  obtain ⟨g, rfl⟩ := (LinearMap.toMatrix b c).surjective B
  rw [← LinearMap.toMatrix_comp, ← exteriorPower_toMatrix_apply,
    exteriorPower.map_comp,
    LinearMap.toMatrix_comp _ (c.exteriorPower n), Matrix.mul_apply]
  simp only [exteriorPower_toMatrix_apply]

end RSFBase
