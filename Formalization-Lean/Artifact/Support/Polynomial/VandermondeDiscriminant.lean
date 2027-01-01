import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-! # Polynomial discriminants and Vandermonde determinants -/

noncomputable section
namespace RSFBase
open Polynomial Matrix

variable {R F : Type*} [CommRing R] [Field F] {m : ℕ}

/-- Ordered differences are the two orientations of each unordered pair.
Their sign is the sign in the resultant formula for the discriminant. -/
theorem prod_offDiag_eq_det_vandermonde_sq (v : Fin m → R) :
    (∏ i, ∏ j ∈ ({i} : Finset (Fin m))ᶜ, (v i - v j)) =
      (-1 : R) ^ (m * (m - 1) / 2) * (vandermonde v).det ^ 2 := by
  have hc : ∑ i : Fin m, (Finset.Ioi i).card = m * (m - 1) / 2 := by
    calc
      _ = ∑ i : Fin m, (Fin.revPerm i).val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.card_Ioi, Fin.revPerm_apply, Fin.val_rev]
        omega
      _ = ∑ i : Fin m, i.val := Equiv.sum_comp _ Fin.val
      _ = _ := by rw [← Finset.sum_range (fun i => i), Finset.sum_range_id]
  rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun j i => v i - v j),
    det_vandermonde, ← hc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_const, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [neg_one_mul, pow_two, ← neg_mul, neg_sub]

/-- Evaluating the derivative of a product of linear factors at a marked root
removes exactly that factor. Repeated roots are allowed. -/
theorem eval_derivative_prod_X_sub_C (v : Fin m → R) (i : Fin m) :
    eval (v i) (derivative (∏ j, (X - C (v j)))) =
      ∏ j ∈ ({i} : Finset (Fin m))ᶜ, (v i - v j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), derivative_mul, derivative_X_sub_C,
    Finset.compl_singleton]
  simp [eval_prod]

/-- The polynomial discriminant, mapped to any field in which the monic polynomial
factors as displayed, is the squared Vandermonde determinant. -/
theorem map_discr_eq_det_vandermonde_sq {p : R[X]} (hp : p.Monic) (hd : p.natDegree = m)
    (φ : R →+* F) (v : Fin m → F) (hv : p.map φ = ∏ i, (X - C (v i))) :
    φ p.discr = (vandermonde v).det ^ 2 := by
  by_cases hm : m = 0
  · cases hm
    rw [eq_C_of_natDegree_eq_zero hd, discr_C, map_one, det_vandermonde]
    simp
  have hp' : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hr := congrArg φ (resultant_deriv hp')
  rw [← resultant_map_map, ← derivative_map, hp.leadingCoeff, mul_one,
    map_mul, map_pow, map_neg, map_one] at hr
  have hd' := hp.natDegree_map φ
  rw [hv] at hd'
  have hder := natDegree_derivative_le (∏ i, (X - C (v i)))
  rw [hv, ← hd', resultant_prod_left _ _ _ _ (by simp) hder] at hr
  simp_rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hder,
    eval_derivative_prod_X_sub_C] at hr
  rw [prod_offDiag_eq_det_vandermonde_sq, hd', hd] at hr
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hr.symm

/-- A monic polynomial with as many distinct displayed roots as its degree
is the product of the corresponding linear factors. -/
theorem map_eq_prod_X_sub_C_of_roots {p : R[X]} (hp : p.Monic) (hd : p.natDegree = m)
    (φ : R →+* F) {v : Fin m → F} (hv : Function.Injective v)
    (hx : ∀ i, eval (v i) (p.map φ) = 0) :
    p.map φ = ∏ i, (X - C (v i)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (hp.map φ) ?_ ?_
  · refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => pairwise_coprime_X_sub_C hv hij)
      fun i _ => ?_
    exact dvd_iff_isRoot.mpr (hx i)
  · rw [hp.natDegree_map, hd, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp

end RSFBase
