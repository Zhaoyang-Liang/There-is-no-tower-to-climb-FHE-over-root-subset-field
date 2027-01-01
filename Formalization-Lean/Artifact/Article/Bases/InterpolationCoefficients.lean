import Artifact.Article.Bases.TupleInterpolation
import Artifact.Article.Bases.DerivativeRatio
import Artifact.Support.RootSubsetFields.TupleDerivative
import Artifact.Support.Polynomial.GridReduceCoeff

/-! # Explicit coefficients of symmetric interpolation and their derivative form -/

namespace RootSubsetFields
open RSFBase Set MvPolynomial

variable {m k : ℕ} {F : Type*} [Field F]

/-- Distinct variables in the tensor product contribute independent coefficients. -/
theorem tupleExtensionCoefficient_eq (h : k ≤ m) (v : Fin m → F)
    (T J : powersetCard (Fin m) k) :
    tupleExtensionCoefficient h v T J =
      (crossProduct v T.val)⁻¹ *
        ∏ i : Fin k, (subsetPoly v T.valᶜ).coeff (((tupleSubsetEquiv h).symm J i).val) := by
  have hp (i : Fin k) :
      (∏ j ∈ T.valᶜ, (X i - C (v j))) =
        Polynomial.aeval (X i : MvPolynomial (Fin k) F) (subsetPoly v T.valᶜ) := by
    simp only [subsetPoly, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      algebraMap_eq]
  rw [tupleExtensionCoefficient, tupleExtensionPolynomial, mul_comm, coeff_C_mul]
  simp_rw [hp]
  rw [coeff_prod_aeval_X (fun _ => subsetPoly v T.valᶜ)]
  rfl

end RootSubsetFields

namespace RSF
open Matrix RSFBase RootSubsetFields Set

variable {m k : ℕ} {F : Type*} [Field F]

/-- Each inverse entry is a product of k univariate coefficients scaled by
the reciprocal of the cross product. -/
theorem monomialMatrix_inv_entry (h : k ≤ m) {v : Fin m → ℂ} (hv : Function.Injective v)
    (J T : powersetCard (Fin m) k) :
    (monomialMatrix h v)⁻¹ J T = (crossProduct v T.val)⁻¹ *
      ∏ i : Fin k, (subsetPoly v T.valᶜ).coeff (((tupleSubsetEquiv h).symm J i).val) := by
  rw [monomialMatrix_inv_eq_coefficient h hv, Matrix.of_apply, tupleExtensionCoefficient_eq]

/-- The signed square of the internal Vandermonde divided by the product
of derivatives is exactly the reciprocal of the cross product. -/
theorem inv_crossProduct_eq_derivative {v : Fin m → F} (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) :
    (crossProduct v T.val)⁻¹ =
      (-1 : F) ^ k.choose 2 * (vandermonde (selectedValues v T)).det ^ 2 /
        ∏ i ∈ T.val, (subsetPoly v Finset.univ).derivative.eval (v i) := by
  let t := (powersetCard.ofFinEmbEquiv.symm T).toEmbedding
  have ht : Finset.univ.map t = T.val :=
    congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply T)
  have hp : (∏ i ∈ T.val, (subsetPoly v Finset.univ).derivative.eval (v i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      eval_derivative_subsetPoly_ne_zero hv _ (Finset.mem_univ i)
  rw [eq_div_iff hp, Finset.prod_congr rfl (fun i (_ : i ∈ T.val) =>
    eval_derivative_subsetPoly v _ (Finset.mem_univ i)), prod_erase_eq_crossProduct v t _ ht,
    mul_comm (_⁻¹), mul_assoc, mul_inv_cancel₀ (crossProduct_ne_zero hv _), mul_one]
  rfl

open Polynomial

/-- The complement polynomial is the exact quotient in the definition of L_T. -/
theorem subsetPoly_compl_eq_trinomial_div (hm : 2 ≤ m) {v : Fin m → ℂ}
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) :
    subsetPoly v T.valᶜ = (X ^ m - X + C (2 : ℂ)) / subsetPoly v T.val := by
  have he : subsetPoly v T.val * subsetPoly v T.valᶜ = subsetPoly v Finset.univ :=
    Finset.prod_mul_prod_compl _ _
  rw [← subsetPoly_trinomial_eq hm v hr hv, ← he,
    ← divByMonic_eq_div _ (subsetPoly_monic v T.val),
    mul_divByMonic_cancel_left _ (subsetPoly_monic v T.val)]

/-- For triples the sign of the internal Vandermonde factor is negative. -/
theorem inv_crossProduct_triple (hm : 2 ≤ m) {v : Fin m → ℂ}
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v)
    (T : powersetCard (Fin m) 3) :
    (crossProduct v T.val)⁻¹ =
      -(vandermonde (selectedValues v T)).det ^ 2 /
        ∏ i ∈ T.val, (X ^ m - X + C (2 : ℂ)).derivative.eval (v i) := by
  rw [inv_crossProduct_eq_derivative hv, subsetPoly_trinomial_eq hm v hr hv]
  norm_num [show Nat.choose 3 2 = 3 by decide]

end RSF
