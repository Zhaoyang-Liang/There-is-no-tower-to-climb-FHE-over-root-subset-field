import Artifact.Support.Polynomial.VandermondeDiscriminant
import Artifact.Support.RootSubsetFields.Rational
import Artifact.Article.Bases.SchurDeterminant
import Artifact.Article.Orders.PolynomialDiscriminant

/-! # Squared evaluation determinants for the trinomial family -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Polynomial Matrix

variable {m k : ℕ} {F : Type*} [Field F] [CharZero F]

/-- Any labeling of all roots and any embedding of the splitting field give
the signed integer polynomial discriminant as the squared determinant. -/
theorem det_vandermonde_trinomial_sq (hm : 2 ≤ m)
    (g : Fin m ≃ Roots (trinomial m)) (j : (trinomial m).SplittingField →ₐ[ℚ] F) :
    (vandermonde (j ∘ root (trinomial m) ∘ g)).det ^ 2 =
      algebraMap ℤ F (intTrinomial m).discr := by
  have hv : Function.Injective (j ∘ root (trinomial m) ∘ g) :=
    j.injective.comp ((distinct _).comp g.injective)
  symm
  refine map_discr_eq_det_vandermonde_sq (intTrinomial_monic hm) (intTrinomial_degree hm) _ _
    (map_eq_prod_X_sub_C_of_roots (intTrinomial_monic hm) (intTrinomial_degree hm) _ hv ?_)
  intro i
  have hx : aeval (root (trinomial m) (g i)) (trinomial m) = 0 :=
    (Polynomial.mem_rootSet.mp (g i).property).2
  rw [eval_map_algebraMap, ← aeval_map_algebraMap ℚ, intTrinomial_map,
    Function.comp_apply, Function.comp_apply, aeval_algHom_apply, hx, map_zero]

/-- The squared determinant of Schur evaluations is the signed polynomial
discriminant raised to the specified binomial exponent. -/
theorem det_schurMatrix_sq_eq_discr (hm : 2 ≤ m) (hk : 1 ≤ k) (h : k ≤ m)
    (g : Fin m ≃ Roots (trinomial m)) (j : (trinomial m).SplittingField →ₐ[ℚ] F) :
    (schurMatrix h (j ∘ root (trinomial m) ∘ g)).det ^ 2 =
      algebraMap ℤ F ((intTrinomial m).discr ^ (m - 2).choose (k - 1)) := by
  have hv : Function.Injective (j ∘ root (trinomial m) ∘ g) :=
    j.injective.comp ((distinct _).comp g.injective)
  rw [det_schurMatrix_sq hm hk h hv, det_vandermonde_trinomial_sq hm g j, map_pow]

end RSF
