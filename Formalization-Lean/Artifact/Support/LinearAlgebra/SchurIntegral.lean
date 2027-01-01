import Artifact.Support.LinearAlgebra.PowerMatrix
import Artifact.Support.LinearAlgebra.SchurValue
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Lifts

/-! # Integral alternant quotients at distinct points -/

namespace RSFBase
open Polynomial Matrix

variable {k m : ℕ}

/-- Vieta's formula descends the monic product to any coefficient ring containing
the elementary symmetric functions, including when the points are repeated. -/
theorem lift_prod_X_sub_C_of_esymm {R E : Type*} [CommRing R] [CommRing E] [Nontrivial E]
    [Algebra R E] (x : Fin k → E)
    (hx : ∀ j, (Finset.univ.val.map x).esymm j ∈ Set.range (algebraMap R E)) :
    ∃ q : R[X], q.Monic ∧ q.natDegree = k ∧ ∀ i, aeval (x i) q = 0 := by
  let p : E[X] := ∏ i, (X - C (x i))
  have hd : p.natDegree = k := by
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hl : p ∈ lifts (algebraMap R E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ≤ k
    · have hc : p.coeff n = (-1) ^ (k - n) * (Finset.univ.val.map x).esymm (k - n) := by
        simpa only [Multiset.map_map, Function.comp_def, Multiset.card_map, Finset.card_val,
          Finset.card_univ, Fintype.card_fin, p, Finset.prod] using
          Multiset.prod_X_sub_C_coeff (Finset.univ.val.map x) (k := n) (by simpa)
      obtain ⟨a, ha⟩ := hx (k - n)
      exact ⟨(-1) ^ (k - n) * a, by rw [hc, map_mul, map_pow, map_neg, map_one, ha]⟩
    · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]⟩
  obtain ⟨q, hq, hdeg, hm⟩ := lifts_and_natDegree_eq_and_monic hl (monic_prod_X_sub_C x _)
  refine ⟨q, hm, hdeg.trans hd, fun i => ?_⟩
  rw [← eval_map_algebraMap, hq]
  unfold p
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- For any column exponents the alternant determinant is the Vandermonde
determinant times an element of the coefficient ring. No distinctness is needed. -/
theorem det_power_eq_det_vandermonde_mul {R E : Type*} [CommRing R] [CommRing E]
    [Nontrivial E] [Algebra R E] (x : Fin k → E)
    (hx : ∀ j, (Finset.univ.val.map x).esymm j ∈ Set.range (algebraMap R E))
    (d : Fin k → ℕ) :
    ∃ a : R, (Matrix.of fun i j => x i ^ d j).det =
      (vandermonde x).det * algebraMap R E a := by
  obtain ⟨q, hq, hdeg, hroots⟩ := lift_prod_X_sub_C_of_esymm x hx
  obtain ⟨B, hB⟩ := powerMatrix_factor q hq hdeg x hroots d
  refine ⟨B.det, ?_⟩
  rw [hB, det_mul, RingHom.map_det, RingHom.mapMatrix_apply]
  rfl

variable {E : Type*} [Field E] {x : Fin k → E}

/-- A subalgebra containing the elementary symmetric functions contains the
Schur determinant quotient evaluated at the same distinct points. -/
theorem schurValue_mem_of_esymm {R : Type*} [CommRing R] [Algebra R E]
    (A : Subalgebra R E) (hx : Function.Injective x)
    (he : ∀ j, (Finset.univ.val.map x).esymm j ∈ A)
    (a : RectTuple k m) : schurValue a x ∈ A := by
  have hr (j : ℕ) : (Finset.univ.val.map x).esymm j ∈ Set.range (algebraMap A E) :=
    ⟨⟨_, he j⟩, rfl⟩
  obtain ⟨z, hz⟩ := det_power_eq_det_vandermonde_mul x hr (fun i => (a i).val + i.val)
  rw [schurValue, hz, mul_div_cancel_left₀ _ (det_vandermonde_ne_zero_iff.mpr hx)]
  exact z.property

/-- The coefficients are integral expressions in the elementary symmetric
functions. Every exponent tuple in the rectangle is allowed. -/
theorem schurValue_mem_adjoin (hx : Function.Injective x) (a : RectTuple k m) :
    schurValue a x ∈ Algebra.adjoin ℤ (Set.range (fun j => (Finset.univ.val.map x).esymm j)) := by
  refine schurValue_mem_of_esymm _ hx (fun j => ?_) a
  exact Algebra.subset_adjoin ⟨j, rfl⟩

/-- The generators with indices 1 through k suffice. -/
theorem schurValue_mem_adjoin_Icc (hx : Function.Injective x) (a : RectTuple k m) :
    schurValue a x ∈ Algebra.adjoin ℤ
      ((fun j => (Finset.univ.val.map x).esymm j) '' Set.Icc 1 k) := by
  refine schurValue_mem_of_esymm _ hx (fun j => ?_) a
  by_cases hj : j ∈ Set.Icc 1 k
  · exact Algebra.subset_adjoin ⟨j, hj, rfl⟩
  by_cases hj0 : j = 0
  · rw [Finset.esymm_map_val, hj0]
    simp
  have hgt : (Finset.univ : Finset (Fin k)).card < j := by
    simp only [Set.mem_Icc, Finset.card_univ, Fintype.card_fin] at *
    omega
  rw [Finset.esymm_map_val, Finset.powersetCard_eq_empty.mpr hgt]
  simp

end RSFBase
