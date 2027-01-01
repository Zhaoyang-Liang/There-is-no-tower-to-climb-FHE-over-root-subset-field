import Artifact.Article.Arithmetic.ProductBound
import Artifact.Support.NumberTheory.CenteredCRT
import Artifact.Support.NumberTheory.TransformRoot
import Artifact.Support.Polynomial.GridNTTReduce

/-! # Batched prime-field arithmetic and exact reconstruction in both integral bases -/

noncomputable section
namespace RSF
open Module Set RSFBase MvPolynomial
open scoped Function

variable {m k n : ℕ} {R : Type*} [CommRing R] {h : k ≤ m}
variable {B S : Basis (powersetCard (Fin m) k) ℤ R}
variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- The actual field calculation. Accumulate only the increasing-frequency
entries and invert the transform once for the entire batch. -/
def productResidue (h : k ≤ m) (n : ℕ) {K : Type*} [Field K] (ζ : K)
    (v u : ι → powersetCard (Fin m) k → ℤ) (J : powersetCard (Fin m) k) : K :=
  coeff (alternantExponent J 1) (gridReduce ((intTrinomial m).map (algebraMap ℤ K))
    (gridPolynomial (gridSumProducts ζ
      (fun i => gridCoeffs n (alternantCombination h ((algebraMap ℤ K) ∘ v i)))
      (fun i => gridCoeffs n (monomialCombination h ((algebraMap ℤ K) ∘ u i))))))

theorem BasisArithmetic.productResidue_eq (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 2 * m - k ≤ n)
    (z w : ι → R) (J : powersetCard (Fin m) k) :
    productResidue h n ζ (S.equivFun ∘ z) (B.equivFun ∘ w) J =
      (S.equivFun (∑ i, z i * w i) J : K) := by
  rw [productResidue, gridReduceOver_gridSumProducts hζ h hn (intTrinomial_monic hm)]
  simp only [Function.comp_apply, H.sum_products, coeff_map, coeff_alternantCombination_sorted,
    algebraMap_int_eq, Int.coe_castRingHom]

omit [Fintype τ] in
/-- Distinct transform primes give the coprimality needed by CRT. -/
theorem primes_pairwise (p : τ → ℕ) [hp : ∀ i, Fact (p i).Prime] (he : Function.Injective p) :
    Pairwise (Nat.Coprime on p) :=
  fun i j hij => (Nat.coprime_primes (hp i).out (hp j).out).mpr (he.ne hij)

/-- The transform lengths are allowed to differ across primes. -/
def reconstructedCoefficients (h : k ≤ m) (n p : τ → ℕ) [∀ i, Fact (p i).Prime]
    (he : Function.Injective p) (ζ : ∀ i, ZMod (p i))
    (v u : ι → powersetCard (Fin m) k → ℤ) (J : powersetCard (Fin m) k) : ℤ :=
  centeredCRT p (primes_pairwise p he) (fun i => productResidue h (n i) (ζ i) v u J)

theorem BasisArithmetic.reconstruct (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    (n p : τ → ℕ) [∀ i, Fact (p i).Prime] (he : Function.Injective p)
    (ζ : ∀ i, ZMod (p i)) (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i))
    (hn : ∀ i, 2 * m - k ≤ n i) (z w : ι → R)
    (hsize : 2 * (k.factorial : ℤ) * 3 ^ k *
        (∑ i, (∑ J, |S.equivFun (z i) J|) * coefficientHeight (B.equivFun (w i))) <
      ((∏ i, p i : ℕ) : ℤ)) :
    reconstructedCoefficients h n p he ζ (S.equivFun ∘ z) (B.equivFun ∘ w) =
      S.equivFun (∑ i, z i * w i) := by
  ext J
  apply centeredCRT_eq
  · exact fun i => H.productResidue_eq hm (hζ i) (hn i) z w J
  · have hJ := (abs_le_coefficientHeight _ J).trans (H.sum_bound hm z w)
    simp only [mul_assoc] at hsize hJ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hJ (by decide : (0 : ℤ) ≤ 2)) hsize

/-- With only the divisibility hypotheses, suitable roots exist and the
last integral change of basis returns the intended monomial coordinates. -/
theorem BasisArithmetic.reconstruct_monomial (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    (n p : τ → ℕ) [∀ i, Fact (p i).Prime] (he : Function.Injective p)
    (hd : ∀ i, n i ∣ p i - 1) (hn : ∀ i, 2 * m - k ≤ n i) :
    ∃ ζ : ∀ i, ZMod (p i), (∀ i, IsPrimitiveRoot (ζ i) (n i)) ∧
      ∀ z w : ι → R, 2 * (k.factorial : ℤ) * 3 ^ k *
        (∑ i, (∑ J, |S.equivFun (z i) J|) * coefficientHeight (B.equivFun (w i))) <
      ((∏ i, p i : ℕ) : ℤ) →
      B.equivFun (S.equivFun.symm
        (reconstructedCoefficients h n p he ζ (S.equivFun ∘ z) (B.equivFun ∘ w))) =
        B.equivFun (∑ i, z i * w i) := by
  choose ζ hζ using fun i => exists_primitiveRoot_zmod (hd i)
  refine ⟨ζ, hζ, fun z w hsize => ?_⟩
  rw [H.reconstruct hm n p he ζ hζ hn z w hsize, LinearEquiv.symm_apply_apply]

end RSF
