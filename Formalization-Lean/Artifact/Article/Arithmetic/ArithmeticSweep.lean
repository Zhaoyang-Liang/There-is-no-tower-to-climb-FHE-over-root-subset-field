import Artifact.Article.Arithmetic.Reconstruction
import Artifact.Article.Arithmetic.TrinomialReductionWeights
import Artifact.Support.Polynomial.TrinomialSweep

/-! # The array implementation of the final reduction and coefficient reads -/

noncomputable section
namespace RSF
open RSFBase Set Polynomial

variable {k m n : ℕ} {R : Type*} [CommRing R]

/-- Exactly m-k high-power visits on each line of a padded grid. -/
def arithmeticSweep (hk : 2 ≤ k) (h : k < m) (hn : 2 * m - k ≤ n)
    (u : (Fin k → Fin n) → R) : (Fin k → Fin n) → R :=
  TrinomialSweep.reduce (by omega : m - k < m) (by omega : m + (m - k) ≤ n) u

theorem arithmeticSweep_eq_gridReduce (hk : 2 ≤ k) (h : k < m) (hn : 2 * m - k ≤ n)
    (p : MvPolynomial (Fin k) R) (hp : ∀ i, p.degreeOf i < 2 * m - k) :
    gridPolynomial (arithmeticSweep hk h hn (gridCoeffs n p)) =
      gridReduce ((intTrinomial m).map (algebraMap ℤ R)) p := by
  have hm : 2 ≤ m := by omega
  unfold arithmeticSweep
  refine TrinomialSweep.reduce_eq_gridReduce _ _ _ ?_ ?_ _ ?_
  · intro j hj
    have he := congrArg (Polynomial.map (algebraMap ℤ R))
      (X_pow_mod_intTrinomial_low hm hj)
    simpa only [Polynomial.map_modByMonic _ (intTrinomial_monic hm),
      Polynomial.map_pow, Polynomial.map_X] using he
  · intro t ht
    have he := congrArg (Polynomial.map (algebraMap ℤ R))
      (X_pow_mod_intTrinomial_high hm (by omega : t + 1 < m))
    simpa only [Polynomial.map_modByMonic _ (intTrinomial_monic hm), Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_ofNat, Polynomial.map_ofNat] using he
  · rw [show m + (m - k) = 2 * m - k by omega]
    exact hp

/-- The increasing tuple J is already a valid address. No more transforms,
sorting or summation are needed for this coefficient. -/
def arithmeticAddress (hmn : m ≤ n) (J : powersetCard (Fin m) k) : Fin k → Fin n :=
  fun i => Fin.castLE hmn (Set.powersetCard.ofFinEmbEquiv.symm J i)

theorem arithmeticAddress_read (hmn : m ≤ n) (u : (Fin k → Fin n) → R)
    (J : powersetCard (Fin m) k) :
    MvPolynomial.coeff (alternantExponent J 1) (gridPolynomial u) =
      u (arithmeticAddress hmn J) :=
  congrFun (gridCoeffs_gridPolynomial u) (arithmeticAddress hmn J)

variable {K : Type*} [Field K] {ζ : K}

theorem arithmeticSweep_gridProduct (hk : 2 ≤ k) (h : k < m) (hn : 2 * m - k ≤ n)
    (hζ : IsPrimitiveRoot ζ n) (v u : powersetCard (Fin m) k → K)
    (J : powersetCard (Fin m) k) :
    arithmeticSweep hk h hn (gridProduct ζ
      (gridCoeffs n (alternantCombination h.le v))
      (gridCoeffs n (monomialCombination h.le u))) (arithmeticAddress (by omega) J) =
    MvPolynomial.coeff (alternantExponent J 1)
      (gridReduce ((intTrinomial m).map (algebraMap ℤ K))
        (alternantCombination h.le v * monomialCombination h.le u)) := by
  rw [gridProduct_alternant_monomial hζ h.le hn,
    ← arithmeticAddress_read _ (arithmeticSweep hk h hn _) J,
    arithmeticSweep_eq_gridReduce hk h hn _ (degreeOf_alternant_monomial_lt h.le v u)]

variable {ι : Type*} [Fintype ι]

/-- Even for a batch the array computation needs only one reduction sweep.
It returns the residue used in the exact reconstruction theorem. -/
theorem productResidue_eq_arithmeticSweep (hk : 2 ≤ k) (h : k < m)
    (hn : 2 * m - k ≤ n) (hζ : IsPrimitiveRoot ζ n)
    (v u : ι → powersetCard (Fin m) k → ℤ) (J : powersetCard (Fin m) k) :
    productResidue h.le n ζ v u J =
      arithmeticSweep hk h hn (gridSumProducts ζ
        (fun i => gridCoeffs n (alternantCombination h.le ((algebraMap ℤ K) ∘ v i)))
        (fun i => gridCoeffs n (monomialCombination h.le ((algebraMap ℤ K) ∘ u i))))
        (arithmeticAddress (by omega) J) := by
  rw [productResidue, gridPolynomial_gridSumProducts_alternant_monomial hζ h.le hn,
    gridSumProducts_alternant_monomial hζ h.le hn,
    ← arithmeticAddress_read _ (arithmeticSweep hk h hn _) J,
    arithmeticSweep_eq_gridReduce]
  intro a
  apply (MvPolynomial.degreeOf_sum_le _ _ _).trans_lt
  exact (Finset.sup_lt_iff (by omega : 0 < 2 * m - k)).mpr fun i _ =>
    degreeOf_alternant_monomial_lt h.le _ _ a

end RSF
