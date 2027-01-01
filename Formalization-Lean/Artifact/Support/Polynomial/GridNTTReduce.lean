import Artifact.Support.Polynomial.GridReduce
import Artifact.Support.LinearAlgebra.GridNTTProduct

/-! # Base change for monic grid reduction and the tensor transform -/

noncomputable section
namespace RSFBase
open Polynomial Set

variable {k m n : ℕ} {R S : Type*} [CommRing R] [CommRing S]


/-- Monic division commutes with arbitrary base change, even when some
coefficients or entire monomials become zero. -/
theorem gridReduce_map (φ : R →+* S) {f : R[X]} (hf : f.Monic) (p : MvPolynomial (Fin k) R) :
    gridReduce (f.map φ) (MvPolynomial.map φ p) = MvPolynomial.map φ (gridReduce f p) := by
  have ha : (algebraMap S (MvPolynomial (Fin k) S)).comp φ =
      (MvPolynomial.map φ).comp (algebraMap R (MvPolynomial (Fin k) R)) := by
    exact RingHom.ext fun r => (MvPolynomial.map_C φ r).symm
  rw [gridReduce, gridReduce, map_sum, Finset.sum_subset (MvPolynomial.support_map_subset φ p)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.coeff_map, map_mul, MvPolynomial.map_C, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_aeval_eq_aeval_map ha, MvPolynomial.map_X, Polynomial.map_modByMonic φ hf,
      Polynomial.map_pow, Polynomial.map_X]
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_mul]

theorem gridReduceOver_map_int {f : ℤ[X]} (hf : f.Monic) (p : MvPolynomial (Fin k) ℤ) :
    gridReduce (f.map (algebraMap ℤ R)) (MvPolynomial.map (algebraMap ℤ R) p) =
      MvPolynomial.map (algebraMap ℤ R) (gridReduce f p) :=
  gridReduce_map _ hf p

theorem map_alternantCombination (φ : R →+* S) (h : k ≤ m)
    (v : powersetCard (Fin m) k → R) :
    MvPolynomial.map φ (alternantCombination h v) = alternantCombination h (φ ∘ v) := by
  simp only [alternantCombination_eq_sum, map_sum, MvPolynomial.map_monomial,
    map_zsmul, Function.comp_apply]

theorem map_monomialCombination (φ : R →+* S) (h : k ≤ m)
    (u : powersetCard (Fin m) k → R) :
    MvPolynomial.map φ (monomialCombination h u) = monomialCombination h (φ ∘ u) := by
  simp only [monomialCombination, map_sum, map_mul, MvPolynomial.map_C, map_monomialSymmValue,
    Function.comp_def, MvPolynomial.map_X]

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Transform the reduced integer inputs, add the compressed frequency products,
invert once, then reduce each variable. The result agrees with performing
the products and grid reduction integrally and mapping the final coefficients. -/
theorem gridReduceOver_gridSumProducts {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (h : k ≤ m) (hn : 2 * m - k ≤ n) {f : ℤ[X]} (hf : f.Monic)
    (v u : ι → powersetCard (Fin m) k → ℤ) :
    gridReduce (f.map (algebraMap ℤ K)) (gridPolynomial (gridSumProducts ζ
      (fun i => gridCoeffs n (alternantCombination h ((algebraMap ℤ K) ∘ v i)))
      (fun i => gridCoeffs n (monomialCombination h ((algebraMap ℤ K) ∘ u i))))) =
    MvPolynomial.map (algebraMap ℤ K) (gridReduce f
      (∑ i, alternantCombination h (v i) * monomialCombination h (u i))) := by
  rw [gridPolynomial_gridSumProducts_alternant_monomial hζ h hn, ← gridReduceOver_map_int hf]
  simp only [map_sum, map_mul, map_alternantCombination, map_monomialCombination]

/-- The corresponding single-product identity. -/
theorem gridReduceOver_gridProduct {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (h : k ≤ m) (hn : 2 * m - k ≤ n) {f : ℤ[X]} (hf : f.Monic)
    (v u : powersetCard (Fin m) k → ℤ) :
    gridReduce (f.map (algebraMap ℤ K)) (gridPolynomial (gridProduct ζ
      (gridCoeffs n (alternantCombination h ((algebraMap ℤ K) ∘ v)))
      (gridCoeffs n (monomialCombination h ((algebraMap ℤ K) ∘ u))))) =
    MvPolynomial.map (algebraMap ℤ K) (gridReduce f
      (alternantCombination h v * monomialCombination h u)) := by
  rw [gridPolynomial_gridProduct_alternant_monomial hζ h hn, ← gridReduceOver_map_int hf,
    map_mul, map_alternantCombination, map_monomialCombination]

end RSFBase
