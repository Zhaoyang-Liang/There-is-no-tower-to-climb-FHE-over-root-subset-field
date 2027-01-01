import Artifact.Support.Polynomial.CrossProduct
import Artifact.Support.LinearAlgebra.SchurValue
import Artifact.Support.LinearAlgebra.Compound
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Reversed Lagrange weights and the top rectangular tuple -/

noncomputable section
namespace RSFBase
open Matrix Polynomial Set

variable {k m : ℕ} {F : Type*} [Field F]

theorem sign_revPerm (k : ℕ) :
    Equiv.Perm.sign (@Fin.revPerm k) = (-1 : ℤˣ) ^ k.choose 2 := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have hs : (∑ i : Fin k, i.val) = k.choose 2 :=
    (Fin.sum_univ_eq_sum_range id k).trans
      ((Finset.sum_range_id k).trans (Nat.choose_two_right k).symm)
  rw [← hs, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Fin.card_Iio j, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Fin.revPerm_apply, Fin.revPerm_apply, ite_eq_right]
  exact fun hij => (Finset.mem_Iio.mp hi).not_gt (Fin.rev_lt_rev.mp hij)

/-- The kth set of reversed powers, divided by the node denominators. -/
def lagrangeRows (k : ℕ) (v : Fin m → F) : Matrix (Fin k) (Fin m) F :=
  Matrix.of fun i r => (∏ j ∈ Finset.univ.erase r, (v r - v j))⁻¹ * v r ^ i.rev.val

/-- Projection of powers below degree m onto the coefficient of degree m−1. -/
theorem sum_pow_div_prod_erase {v : Fin m → F} (hv : Function.Injective v)
    {d : ℕ} (hd : d < m) :
    (∑ i, v i ^ d / ∏ j ∈ Finset.univ.erase i, (v i - v j)) =
      if m - 1 = d then 1 else 0 := by
  have h : (X ^ d : F[X]).degree < (Finset.univ : Finset (Fin m)).card := by
    rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hd
  simpa only [Finset.card_univ, Fintype.card_fin, coeff_X_pow, eval_pow, eval_X]
    using (Lagrange.coeff_eq_sum hv.injOn h).symm

/-- The selected exponents give an upper triangular matrix. Its diagonal
is one at positions reaching the top of the rectangle and zero elsewhere. -/
theorem det_lagrangeRows_mul_powers (h : k ≤ m) {v : Fin m → F}
    (hv : Function.Injective v) (a : RectTuple k m) :
    (lagrangeRows k v *
      Matrix.of fun r j => v r ^ ((a j).val + j.val)).det =
      if ∀ i, (a i).val = m - k then 1 else 0 := by
  let B : Matrix (Fin m) (Fin k) F := Matrix.of fun r j => v r ^ ((a j).val + j.val)
  let M := lagrangeRows k v * B
  have hentry (i j : Fin k) (hji : j ≤ i) :
      M i j = if m - 1 = i.rev.val + ((a j).val + j.val) then 1 else 0 := by
    have hd : i.rev.val + ((a j).val + j.val) < m := by
      have := (a j).isLt
      rw [Fin.val_rev]
      omega
    rw [← sum_pow_div_prod_erase hv hd]
    simp only [M, B, lagrangeRows, Matrix.mul_apply, Matrix.of_apply, pow_add,
      div_eq_inv_mul, mul_assoc]
  have hupper : M.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    rw [hentry i j hji.le, ite_eq_right]
    have := (a j).isLt
    rw [Fin.val_rev]
    omega
  have hdiag (i : Fin k) : M i i = if (a i).val = m - k then 1 else 0 := by
    rw [hentry i i le_rfl, Fin.val_rev]
    have := (a i).isLt
    exact if_congr (by omega) rfl rfl
  change M.det = _
  rw [Matrix.det_of_isUpperTriangular hupper]
  simp only [hdiag, Finset.prod_ite_zero, Finset.mem_univ, forall_const, Finset.prod_const_one]

/-- Cauchy-Binet in full size on both outer index types. -/
theorem det_mul_eq_sum_fin {R : Type*} [CommRing R] (A : Matrix (Fin k) (Fin m) R)
    (B : Matrix (Fin m) (Fin k) R) :
    (A * B).det = ∑ T : powersetCard (Fin m) k,
      (A.submatrix id (powersetCard.ofFinEmbEquiv.symm T)).det *
      (B.submatrix (powersetCard.ofFinEmbEquiv.symm T) id).det := by
  let e : Fin k ↪o Fin k := OrderEmbedding.ofStrictMono id strictMono_id
  let s := powersetCard.ofFinEmbEquiv e
  have hs : ⇑(powersetCard.ofFinEmbEquiv.symm s) = id := by
    rw [show powersetCard.ofFinEmbEquiv.symm s = e from Equiv.symm_apply_apply _ _]
    rfl
  simpa only [hs, submatrix_id_id] using det_submatrix_mul_eq_sum A B s s

/-- The permutation sign on reversing the powers cancels the sign from
the ordered pairs of selected nodes in the Lagrange denominators. -/
theorem det_lagrangeRows_submatrix {v : Fin m → F} (hv : Function.Injective v)
    (t : Fin k ↪ Fin m) (T : Finset (Fin m)) (ht : Finset.univ.map t = T) :
    ((lagrangeRows k v).submatrix id t).det =
      ((vandermonde (v ∘ t)).det * crossProduct v T)⁻¹ := by
  let w := fun i : Fin m => ∏ j ∈ Finset.univ.erase i, (v i - v j)
  let V := vandermonde (v ∘ t)
  have hw : (∏ j, w (t j)) = (-1 : F) ^ k.choose 2 * V.det ^ 2 * crossProduct v T := by
    rw [← Finset.prod_map, ht]
    exact prod_erase_eq_crossProduct v t T ht
  have hd : V.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr (hv.comp t.injective)
  have hc := crossProduct_ne_zero hv T
  have he : (lagrangeRows k v).submatrix id t =
      Matrix.of fun i j => (w (t j))⁻¹ * (Vᵀ.submatrix Fin.revPerm id) i j := by
    ext i j
    simp only [lagrangeRows, w, V, submatrix_apply, Matrix.of_apply, transpose_apply,
      vandermonde_apply, Fin.revPerm_apply, id_eq, Function.comp_apply]
  rw [he, Matrix.det_mul_row, Matrix.det_permute, det_transpose, sign_revPerm,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Finset.prod_inv_distrib, hw]
  change _ = (V.det * crossProduct v T)⁻¹
  field_simp

/-- Summing over subsets extracts the coefficient of the top rectangular
Schur polynomial. In the Schur basis this coefficient is zero or one. -/
theorem sum_schurValue_div_crossProduct (h : k ≤ m) {v : Fin m → F}
    (hv : Function.Injective v) (a : RectTuple k m) :
    (∑ T : powersetCard (Fin m) k,
      schurValue a (v ∘ powersetCard.ofFinEmbEquiv.symm T) / crossProduct v T.val) =
      if ∀ i, (a i).val = m - k then 1 else 0 := by
  rw [← det_lagrangeRows_mul_powers h hv a, det_mul_eq_sum_fin]
  refine Finset.sum_congr rfl fun T _ => ?_
  let t := (powersetCard.ofFinEmbEquiv.symm T).toEmbedding
  have ht : Finset.univ.map t = T.val :=
    congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply T)
  rw [show ((lagrangeRows k v).submatrix id (powersetCard.ofFinEmbEquiv.symm T)).det =
        ((vandermonde (v ∘ t)).det * crossProduct v T.val)⁻¹ from
      det_lagrangeRows_submatrix hv t T.val ht, schurValue, div_div, div_eq_inv_mul]
  rfl

end RSFBase
