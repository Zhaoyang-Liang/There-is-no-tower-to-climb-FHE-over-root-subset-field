import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-! # Characteristic polynomial of generic multiplication before and after reduction -/

noncomputable section
namespace RSFBase
open Module Matrix Polynomial

variable {I ι A S L : Type*} [Fintype I] [DecidableEq I] [Fintype ι]
    [CommRing A] [CommRing S] [IsDomain S] [CommRing L]

/-- An intertwiner with nonzero determinant suffices over an integral domain.
No inverse of its determinant is needed. -/
theorem charpoly_eq_of_intertwining (U M D : Matrix I I S) (hu : U.det ≠ 0)
    (h : U * M = D * U) : M.charpoly = D.charpoly := by
  let φ : Matrix I I S →+* Matrix I I S[X] := Polynomial.C.mapMatrix
  have hu' : (φ U).det ≠ 0 := by
    change (Polynomial.C.mapMatrix U).det ≠ 0
    rw [← RingHom.map_det]
    exact Polynomial.C_ne_zero.mpr hu
  have h' : φ U * M.charmatrix = D.charmatrix * φ U := by
    change φ U * (Matrix.scalar I Polynomial.X - φ M) =
      (Matrix.scalar I Polynomial.X - φ D) * φ U
    rw [mul_sub, sub_mul, ← map_mul, h, map_mul,
      (Matrix.scalar_commute Polynomial.X (Commute.all _) (φ U)).eq]
  apply mul_left_cancel₀ hu'
  rw [Matrix.charpoly, Matrix.charpoly, mul_comm (φ U).det D.charmatrix.det,
    ← Matrix.det_mul, ← Matrix.det_mul, h']

/-- Distinct homomorphisms into an integral domain are linearly independent,
even when evaluated only on the chosen integral basis. -/
theorem hom_matrix_det_ne_zero (b : Basis I ℤ A) (f : I → A →ₐ[ℤ] S)
    (hf : Function.Injective f) : (Matrix.of fun i j => f i (b j)).det ≠ 0 := by
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_row
  let l := (b.constr (M' := S) S).symm
  exact ((linearIndependent_algHom_toLinearMap ℤ A S).comp f hf).map' l.toLinearMap
    (LinearMap.ker_eq_bot.mpr l.injective)

/-- Simultaneous factorization for multiplication by a weighted family
of elements of any finite free integral algebra. -/
theorem weighted_charpoly_homs (b : Basis I ℤ A) (f : I → A →ₐ[ℤ] S)
    (hf : Function.Injective f) (x : ι → A) (w : ι → S) :
    Matrix.charpoly (∑ j, w j • (Algebra.leftMulMatrix b (x j)).map (algebraMap ℤ S)) =
      ∏ i, (Polynomial.X - Polynomial.C (∑ j, w j * f i (x j))) := by
  let U := Matrix.of fun i k => f i (b k)
  have hm (z : A) (i k : I) :
      (U * (Algebra.leftMulMatrix b z).map (algebraMap ℤ S)) i k = f i z * U i k := by
    have he := congrArg (f i) (b.sum_repr (z * b k))
    rw [map_sum, map_mul (f i)] at he
    rw [Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro j _
    rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, map_zsmul, zsmul_eq_mul,
      eq_intCast, mul_comm]
    rfl
  rw [← Matrix.charpoly_diagonal]
  apply charpoly_eq_of_intertwining U _ _ (hom_matrix_det_ne_zero b f hf)
  rw [Matrix.mul_sum]
  ext i k
  rw [Matrix.sum_apply, Matrix.diagonal_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hm, mul_assoc]

/-- Taking independent variables as weights records the full tuple of
values at each homomorphism, before reduction. -/
theorem generic_charpoly_homs (b : Basis I ℤ A) (f : I → A →ₐ[ℤ] S)
    (hf : Function.Injective f) (x : ι → A) :
    Matrix.charpoly (∑ j, (MvPolynomial.X j : MvPolynomial ι S) •
      (Algebra.leftMulMatrix b (x j)).map (algebraMap ℤ (MvPolynomial ι S))) =
    ∏ i, (Polynomial.X - Polynomial.C
      (∑ j, MvPolynomial.X j * MvPolynomial.C (f i (x j)))) := by
  let g : I → A →ₐ[ℤ] MvPolynomial ι S := fun i => MvPolynomial.C.toIntAlgHom.comp (f i)
  have hg : Function.Injective g := by
    intro i j hij
    apply hf
    ext a
    exact MvPolynomial.C_injective ι S (DFunLike.congr_fun hij a)
  exact weighted_charpoly_homs b g hg x MvPolynomial.X

/-- The generic factorization specializes along every homomorphism S → L.
Distinct homomorphisms can coincide after reduction, so multiplicities are retained. -/
theorem generic_charpoly_reduction (b : Basis I ℤ A) (f : I → A →ₐ[ℤ] S)
    (hf : Function.Injective f) (x : ι → A) (π : S →+* L) :
    Matrix.charpoly (∑ j, (MvPolynomial.X j : MvPolynomial ι L) •
      (Algebra.leftMulMatrix b (x j)).map (algebraMap ℤ (MvPolynomial ι L))) =
    ∏ i, (Polynomial.X - Polynomial.C
      (∑ j, MvPolynomial.X j * MvPolynomial.C (π (f i (x j))))) := by
  let φ : MvPolynomial ι S →+* MvPolynomial ι L := MvPolynomial.map π
  have hm : (∑ j, (MvPolynomial.X j : MvPolynomial ι S) •
      (Algebra.leftMulMatrix b (x j)).map (algebraMap ℤ (MvPolynomial ι S))).map φ =
      ∑ j, (MvPolynomial.X j : MvPolynomial ι L) •
      (Algebra.leftMulMatrix b (x j)).map (algebraMap ℤ (MvPolynomial ι L)) := by
    ext i k : 1
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast,
      map_sum, map_mul, map_intCast, φ, MvPolynomial.map_X]
  rw [← hm, Matrix.charpoly_map, generic_charpoly_homs b f hf x]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X]
  simp only [φ, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]

section Orders

open scoped NumberField

variable {K Ω τ : Type*} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Fintype τ]
    (A : Subalgebra ℤ K) (b : Basis I ℤ A)

/-- Restrict an embedding of the fraction field to the order. Its values
are integral because the order is finite over ℤ. -/
def orderEmbeddingIntoIntegers (σ : K →ₐ[ℚ] Ω) : A →ₐ[ℤ] 𝓞 Ω :=
  let _ := Module.Finite.of_basis b
  let h := (σ.toRingHom.comp A.val.toRingHom).toIntAlgHom
  h.codRestrict (integralClosure ℤ Ω) (fun x => (IsIntegral.of_finite ℤ x).map h)

omit [DecidableEq I] in
theorem orderEmbeddingIntoIntegers_apply (σ : K →ₐ[ℚ] Ω) (x : A) :
    (orderEmbeddingIntoIntegers A b σ x : Ω) = σ x.val := rfl

omit [DecidableEq I] in
/-- Distinct embeddings remain distinct on a full order. -/
theorem orderEmbeddingIntoIntegers_injective [IsFractionRing A K] :
    Function.Injective (orderEmbeddingIntoIntegers (Ω := Ω) A b) := by
  intro σ τ h
  have he : σ.toRingHom = τ.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    exact congrArg (fun y : 𝓞 Ω => (y : Ω)) (DFunLike.congr_fun h x)
  exact AlgHom.ext fun x => DFunLike.congr_fun he x

/-- Multiplication on an order, factored over its embedding values in an
integral splitting ring and specialized by any residue homomorphism.
The embedding labels may differ from the labels of the integral basis. -/
theorem generic_charpoly_order_reduction [IsFractionRing A K]
    (σ : τ → K →ₐ[ℚ] Ω) (hσ : Function.Injective σ) (hc : Fintype.card I = Fintype.card τ)
    (x : ι → A) (π : 𝓞 Ω →+* L) :
    Matrix.charpoly (∑ j, (MvPolynomial.X j : MvPolynomial ι L) •
      (Algebra.leftMulMatrix b (x j)).map (algebraMap ℤ (MvPolynomial ι L))) =
    ∏ t, (Polynomial.X - Polynomial.C
      (∑ j, MvPolynomial.X j * MvPolynomial.C (π (orderEmbeddingIntoIntegers A b (σ t) (x j))))) := by
  let e := Fintype.equivOfCardEq hc
  let f := orderEmbeddingIntoIntegers A b ∘ σ
  have hf : Function.Injective f := (orderEmbeddingIntoIntegers_injective A b).comp hσ
  exact (generic_charpoly_reduction b (f ∘ e) (hf.comp e.injective) x π).trans
    (e.prod_comp (fun t => Polynomial.X - Polynomial.C
      (∑ j, MvPolynomial.X j * MvPolynomial.C (π (f t (x j))))))

end Orders
end RSFBase
