import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Hom.PowersetCard

/-! # Remainder matrices with the shifted last polynomial -/

noncomputable section
namespace RSFBase

open Polynomial

variable {R : Type*} [CommRing R] {F G : R[X]} {k m : ℕ}

/-- The powers of X up to degree m-2, followed by (F-F(0))/X. -/
def remainderPolynomial (F : R[X]) (j : Fin m) : R[X] :=
  if j.val + 1 = m then F.divX else X ^ j.val

/-- Coefficients of remainders modulo G, listed in ascending order. -/
def remainderMatrix (k m : ℕ) (F G : R[X]) : Matrix (Fin k) (Fin m) R :=
  Matrix.of fun i j => (remainderPolynomial F j %ₘ G).coeff i.val

/-- The maximal minor on the columns of J in increasing order. -/
def remainderMinor (F G : R[X]) (J : Set.powersetCard (Fin m) k) : R :=
  ((remainderMatrix k m F G).submatrix id (Set.powersetCard.ofFinEmbEquiv.symm J)).det

theorem remainderPolynomial_monic [Nontrivial R] (hF : F.Monic) (hm : F.natDegree = m)
    (j : Fin m) : (remainderPolynomial F j).Monic := by
  rw [remainderPolynomial]
  split
  · change F.divX.coeff F.divX.natDegree = 1
    rw [coeff_divX, natDegree_divX_eq_natDegree_tsub_one,
      Nat.sub_add_cancel (show 1 ≤ F.natDegree by omega)]
    exact hF
  · exact monic_X_pow _

theorem natDegree_remainderPolynomial [Nontrivial R] (_hF : F.Monic) (hm : F.natDegree = m)
    (j : Fin m) : (remainderPolynomial F j).natDegree = j.val := by
  rw [remainderPolynomial]
  split
  · rw [natDegree_divX_eq_natDegree_tsub_one, hm]
    omega
  · rw [natDegree_X_pow]

theorem map_remainderPolynomial {S : Type*} [CommRing S] (f : R →+* S) (F : R[X]) (j : Fin m) :
    (remainderPolynomial F j).map f = remainderPolynomial (F.map f) j := by
  simp only [remainderPolynomial]
  split
  · ext i
    rw [coeff_map, coeff_divX, coeff_divX, coeff_map]
  · rw [Polynomial.map_pow, map_X]

theorem eval_remainderMatrix {E : Type*} [CommRing E] (f : R →+* E)
    (hG : G.Monic) (hk : G.natDegree = k) (y : E) (hy : G.eval₂ f y = 0) (j : Fin m) :
    ∑ i : Fin k, y ^ i.val * f (remainderMatrix k m F G i j) =
      (remainderPolynomial F j).eval₂ f y := by
  have hdeg : G.degree ≤ (k : WithBot ℕ) := hk ▸ degree_le_natDegree
  rw [← eval₂_modByMonic_eq_self_of_root hy, ← sum_modByMonic_coeff hG hdeg,
    eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_monomial, mul_comm]
  rfl

theorem map_remainderMatrix {S : Type*} [CommRing S] (f : R →+* S)
    (k m : ℕ) (F : R[X]) (hG : G.Monic) :
    (remainderMatrix k m F G).map f = remainderMatrix k m (F.map f) (G.map f) := by
  ext i j
  simp only [Matrix.map_apply, remainderMatrix, Matrix.of_apply, ← coeff_map,
    map_modByMonic f hG, map_remainderPolynomial]

theorem map_remainderMinor {S : Type*} [CommRing S] (f : R →+* S) (F : R[X]) (hG : G.Monic)
    (J : Set.powersetCard (Fin m) k) :
    f (remainderMinor F G J) = remainderMinor (F.map f) (G.map f) J := by
  rw [remainderMinor, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map,
    map_remainderMatrix f k m F hG]
  rfl

end RSFBase
