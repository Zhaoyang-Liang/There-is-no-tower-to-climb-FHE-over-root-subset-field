import Artifact.Support.LinearAlgebra.MonicMinorBasis
import Artifact.Support.Polynomial.RemainderMinor

/-! # A basis from the maximal minors of a translated remainder matrix -/

namespace RSFBase

open Matrix Polynomial Module Set

variable {k m : ℕ} {A E : Type*} [CommRing A] [Field E]

/-- Evaluating the remainders multiplies every maximal minor by the same
Vandermonde determinant. -/
theorem remainderMinor_eval_eq (f : A →+* E) (F G : A[X]) (hG : G.Monic)
    (hk : G.natDegree = k) (y : Fin k → E) (hy : ∀ i, G.eval₂ f (y i) = 0)
    (J : powersetCard (Fin m) k) :
    (vandermonde y).det * f (remainderMinor F G J) =
      ((Matrix.of fun i j => (remainderPolynomial F j).eval₂ f (y i)).submatrix id
        (powersetCard.ofFinEmbEquiv.symm J)).det := by
  have he : (Matrix.of fun i (j : Fin m) => (remainderPolynomial F j).eval₂ f (y i)) =
      vandermonde y * (remainderMatrix k m F G).map f := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply]
    simp only [vandermonde_apply, Matrix.map_apply]
    exact (eval_remainderMatrix f hG hk (y i) (hy i) j).symm
  rw [he, Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.det_mul,
    Matrix.submatrix_map, remainderMinor, RingHom.map_det, RingHom.mapMatrix_apply]
  rfl

/-- Translation preserves the Vandermonde determinant, including its sign. -/
theorem det_vandermonde_sub_const (x : Fin k → E) (r : E) :
    (vandermonde (fun i => x i - r)).det = (vandermonde x).det := by
  simp only [det_vandermonde, sub_sub_sub_cancel_right]

/-- The columns of the remainder matrix are indexed by the powers up to m-2
and the shifted polynomial (F-F₀)/X. The translation r is arbitrary. -/
theorem remainderMinor_basis (h : k ≤ m) (f : A →+* E) (hf : Function.Injective f)
    {x : Fin k → E} (hx : Function.Injective x)
    (s : Basis (RectTuple k m) ℤ A) (hs : ∀ a, f (s a) = schurValue a x)
    (F : ℤ[X]) (hF : F.Monic) (hm : F.natDegree = m)
    (G : A[X]) (hG : G.Monic) (hk : G.natDegree = k)
    (r : ℤ) (hy : ∀ i, G.eval₂ f (x i - r) = 0) :
    ∃ b : Basis (powersetCard (Fin m) k) ℤ A,
      ∀ J, b J = remainderMinor (F.map (algebraMap ℤ A)) G J := by
  let Q : Fin m → ℤ[X] := fun j => (remainderPolynomial F j).comp (X - C r)
  have hQ (j : Fin m) : (Q j).Monic :=
    (remainderPolynomial_monic hF hm j).comp (monic_X_sub_C _) (by rw [natDegree_X_sub_C]; exact one_ne_zero)
  have hd (j : Fin m) : (Q j).natDegree = j.val := by
    unfold Q
    rw [natDegree_comp, natDegree_remainderPolynomial hF hm, natDegree_X_sub_C, mul_one]
  refine basis_of_normalized_monic_minors h hx Q hQ hd f.toIntAlgHom.toLinearMap hf s hs
    (fun J => remainderMinor (F.map (algebraMap ℤ A)) G J) ?_
  intro J
  let y (i : Fin k) := x i - (r : E)
  have he := remainderMinor_eval_eq f (F.map (algebraMap ℤ A)) G hG hk y hy J
  rw [show (vandermonde y).det = _ from det_vandermonde_sub_const x (r : E)] at he
  refine he.trans ?_
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Q, eval₂_comp, eval₂_sub,
    eval₂_X, eval₂_C, ← map_remainderPolynomial, eval₂_map, y]
  have hc : f.comp (algebraMap ℤ A) = algebraMap ℤ E := Subsingleton.elim _ _
  rw [hc]
  rfl

end RSFBase
