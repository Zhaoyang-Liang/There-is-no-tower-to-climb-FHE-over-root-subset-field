import Artifact.Support.RootSubsetFields.TupleExtension
import Artifact.Support.LinearAlgebra.SymmetricExpansion

/-! # Symmetric interpolation polynomials for the tuple extension -/

noncomputable section
namespace RootSubsetFields

open RSFBase MvPolynomial Set

variable {m k : ℕ} {F : Type*} [Field F]

/-- The column for T is obtained by evaluating the complementary factor in
each coordinate and normalizing by the cross product. -/
def tupleExtensionPolynomial (v : Fin m → F) (T : powersetCard (Fin m) k) :
    MvPolynomial (Fin k) F :=
  (∏ a : Fin k, ∏ j ∈ T.valᶜ, (X a - C (v j))) * C (crossProduct v T.val)⁻¹

theorem aeval_tupleExtensionPolynomial (v : Fin m → F) (T : powersetCard (Fin m) k)
    (I : Fin k → Fin m) :
    aeval (v ∘ I) (tupleExtensionPolynomial v T) = tupleExtension k v I T := by
  simp only [tupleExtensionPolynomial, tupleExtension, Matrix.of_apply, map_mul, map_prod,
    map_sub, aeval_X, aeval_C, Function.comp_apply,
    complementEval, subsetPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, div_eq_mul_inv]
  rfl

theorem tupleExtensionPolynomial_isSymmetric (v : Fin m → F) (T : powersetCard (Fin m) k) :
    (tupleExtensionPolynomial v T).IsSymmetric := by
  intro σ
  simp only [tupleExtensionPolynomial, map_mul, map_prod, map_sub, rename_X, rename_C]
  rw [Equiv.prod_comp σ (fun a => ∏ j ∈ T.valᶜ, (X a - C (v j)))]

theorem degreeOf_tupleExtensionPolynomial (v : Fin m → F) (T : powersetCard (Fin m) k)
    (i : Fin k) : degreeOf i (tupleExtensionPolynomial v T) ≤ m - k := by
  refine (degreeOf_mul_C_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  calc
    _ ≤ ∑ a : Fin k, ∑ _j ∈ T.valᶜ, if i = a then 1 else 0 := by
      refine Finset.sum_le_sum fun a _ => (degreeOf_prod_le _ _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => (degreeOf_sub_le _ _ _).trans ?_
      rw [degreeOf_X, degreeOf_C, max_eq_left (Nat.zero_le _)]
    _ = m - k := by
      rw [Finset.sum_comm]
      simp [Finset.card_compl]

/-- The coefficient for exponent tuple J in the column interpolating T. -/
def tupleExtensionCoefficient (h : k ≤ m) (v : Fin m → F) (T J : powersetCard (Fin m) k) : F :=
  coeff (Finsupp.equivFunOnFinite.symm fun i => ((tupleSubsetEquiv h).symm J i).val)
    (tupleExtensionPolynomial v T)

/-- The full column, including all repeated-coordinate entries, is a linear
combination of the monomial orbit sums indexed by k-subsets. -/
theorem tupleExtension_column_expansion_eq (h : k ≤ m) (v : Fin m → F)
    (T : powersetCard (Fin m) k) :
    ∀ I : Fin k → Fin m,
      tupleExtension k v I T = ∑ J : powersetCard (Fin m) k,
        monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) (v ∘ I) *
          tupleExtensionCoefficient h v T J := by
  let _ : Finite (RectTuple k m) := Finite.of_equiv _ (tupleSubsetEquiv h).symm
  let _ := Fintype.ofFinite (RectTuple k m)
  intro I
  have he := congrArg (aeval (R := F) (v ∘ I)) (eq_sum_monomialSymmValue (m := m)
    (tupleExtensionPolynomial_isSymmetric v T) (degreeOf_tupleExtensionPolynomial v T))
  rw [aeval_tupleExtensionPolynomial, map_sum] at he
  rw [he, ← (tupleSubsetEquiv h).symm.sum_comp]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, aeval_monomialSymmValue, smul_eq_mul, mul_comm]
  rfl

/-- The full column, including all repeated-coordinate entries, is a linear
combination of the monomial orbit sums indexed by k-subsets. -/
theorem tupleExtension_column_expansion (h : k ≤ m) (v : Fin m → F)
    (T : powersetCard (Fin m) k) :
    ∃ c : powersetCard (Fin m) k → F, ∀ I : Fin k → Fin m,
      tupleExtension k v I T = ∑ J : powersetCard (Fin m) k,
        monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) (v ∘ I) * c J :=
  ⟨tupleExtensionCoefficient h v T, tupleExtension_column_expansion_eq h v T⟩

end RootSubsetFields
