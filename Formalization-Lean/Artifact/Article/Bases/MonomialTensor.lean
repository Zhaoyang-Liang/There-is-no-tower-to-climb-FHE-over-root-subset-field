import Artifact.Support.Analysis.MonomialExpansion
import Artifact.Support.LinearAlgebra.TensorPowerMatrix
import Artifact.Article.Bases.TupleMonomialMatrix

/-! # Ordered-tuple evaluation by tensor powers of the Vandermonde matrix -/

namespace RSF

open RSFBase Matrix

/-- Expanding the exponent orbits before tensor evaluation allows all ordered
tuples of labels, including tuples with repeated entries. -/
theorem tensorPowerMatrix_mul_monomialExpansion {k m : ℕ} (h : k ≤ m) (v : Fin m → ℂ)
    (c : ℂ) :
    tensorPowerMatrix k (c • vandermonde v) * monomialExpansion h =
      c ^ k • tupleMonomialMatrix h v := by
  ext I J
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, tupleMonomialMatrix, Matrix.of_apply,
    ← sum_mul_monomialExpansion h (v ∘ I) J, Finset.mul_sum]
  simp only [tensorPowerMatrix_apply, Matrix.smul_apply, smul_eq_mul, vandermonde_apply,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Function.comp_apply, mul_assoc]

end RSF
