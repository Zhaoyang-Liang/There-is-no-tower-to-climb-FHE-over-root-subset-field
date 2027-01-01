import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.ZMod

/-! # Recovering all points from a generic multiplication polynomial -/

namespace RSFBase
open Matrix Module Polynomial

variable {I ι τ R B L : Type*} [Fintype I] [DecidableEq I] [Fintype ι] [Fintype τ]
    [CommRing R] [CommRing B] [CommRing L] [IsDomain L]

/-- Evaluating a basis at a point gives a nonzero left eigenvector for
every multiplication matrix, with eigenvalue the evaluation at that point. -/
theorem eval_weighted_charpoly [Algebra R B] [Algebra R L]
    (b : Basis I R B) (f : B →ₐ[R] L) (x : ι → B) (c : ι → L) :
    Polynomial.eval (∑ i, c i * f (x i))
      (Matrix.charpoly (∑ i, c i • (Algebra.leftMulMatrix b (x i)).map (algebraMap R L))) = 0 := by
  let v : I → L := fun j => f (b j)
  have hv : v ≠ 0 := by
    intro h
    have h0 : f.toLinearMap = 0 := b.ext fun i => congrFun h i
    exact one_ne_zero ((map_one f).symm.trans (DFunLike.congr_fun h0 1))
  have he (z : B) (k : I) :
      (v ᵥ* (Algebra.leftMulMatrix b z).map (algebraMap R L)) k = f z * v k := by
    have H := congrArg f (b.sum_repr (z * b k))
    rw [map_sum, map_mul f] at H
    rw [vecMul_apply, dotProduct]
    refine Eq.trans (Finset.sum_congr rfl ?_) H
    intro i _
    rw [Matrix.col_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, map_smul,
      Algebra.smul_def, mul_comm]
  rw [Matrix.eval_charpoly]
  by_contra h
  apply hv
  apply Matrix.eq_zero_of_vecMul_eq_zero h
  rw [vecMul_sub, sub_eq_zero, vecMul_sum, Matrix.scalar_apply]
  funext k
  rw [vecMul_diagonal, mul_comm, Finset.sum_mul, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [vecMul_smul, Pi.smul_apply, smul_eq_mul, he, mul_assoc]

/-- A factorization into labelled linear forms includes every point,
even when there are repeated labels or nilpotents in the algebra. -/
theorem exists_agree_of_generic_charpoly {p : ℕ} [Algebra (ZMod p) B] [Algebra (ZMod p) L]
    (b : Basis I (ZMod p) B) (ρ : τ → B →+* L) (x : ι → B)
    (h : Matrix.charpoly (∑ j, (MvPolynomial.X j : MvPolynomial ι L) •
          (Algebra.leftMulMatrix b (x j)).map (algebraMap (ZMod p) (MvPolynomial ι L))) =
        ∏ t, (Polynomial.X - Polynomial.C
          (∑ j, MvPolynomial.X j * MvPolynomial.C (ρ t (x j)))))
    (f : B →+* L) : ∃ t, ∀ j, f (x j) = ρ t (x j) := by
  classical
  let g : B →+* MvPolynomial ι L := MvPolynomial.C.comp f
  let l : B →ₐ[ZMod p] MvPolynomial ι L :=
    { g with
      commutes' := fun r => DFunLike.congr_fun
        (Subsingleton.elim (g.comp (algebraMap (ZMod p) B))
          (algebraMap (ZMod p) (MvPolynomial ι L))) r }
  have H := eval_weighted_charpoly b l x MvPolynomial.X
  rw [h, eval_prod, Finset.prod_eq_zero_iff] at H
  obtain ⟨t, _, ht⟩ := H
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at ht
  refine ⟨t, fun j => ?_⟩
  change (∑ i, MvPolynomial.X i * MvPolynomial.C (f (x i))) = _ at ht
  have H' := congrArg (MvPolynomial.eval (fun i => if i = j then (1 : L) else 0)) ht
  simpa [map_sum] using H'

/-- A generic polynomial computed on a basis detects all ring homomorphisms. -/
theorem surjective_of_generic_charpoly {p : ℕ} [Algebra (ZMod p) B] [Algebra (ZMod p) L]
    (b : Basis I (ZMod p) B) (ρ : τ → B →+* L)
    (h : Matrix.charpoly (∑ j, (MvPolynomial.X j : MvPolynomial I L) •
          (Algebra.leftMulMatrix b (b j)).map (algebraMap (ZMod p) (MvPolynomial I L))) =
        ∏ t, (Polynomial.X - Polynomial.C
          (∑ j, MvPolynomial.X j * MvPolynomial.C (ρ t (b j))))) :
    Function.Surjective ρ := by
  intro f
  obtain ⟨t, ht⟩ := exists_agree_of_generic_charpoly b ρ b h f
  refine ⟨t, RingHom.ext fun z => ?_⟩
  rw [← b.sum_repr z, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := DFunLike.congr_fun (Subsingleton.elim
    ((ρ t).comp (algebraMap (ZMod p) B)) (f.comp (algebraMap (ZMod p) B))) (b.repr z i)
  rw [RingHom.comp_apply, RingHom.comp_apply] at hc
  rw [Algebra.smul_def, map_mul, map_mul, hc, ht]

end RSFBase
