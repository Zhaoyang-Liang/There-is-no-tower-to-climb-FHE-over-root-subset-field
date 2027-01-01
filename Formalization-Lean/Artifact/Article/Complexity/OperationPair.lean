import Artifact.Article.Arithmetic.TrinomialReductionWeights
import Artifact.Support.Polynomial.TrinomialSweep

/-! # Dense products and frequency-pair matrix applications -/

noncomputable section
namespace RSF.OperationCost
open RSFBase Set Matrix

variable {k m n r : ℕ} {R : Type*} [CommRing R]

/-- The number of active high exponents is independent of the number of
axes. This includes m−1 in the dense trace grid and m−3 for key slices. -/
theorem sweep_eq_gridReduce (hm : 2 ≤ m) (hr : r < m) (hn : m + r ≤ n)
    (p : MvPolynomial (Fin k) R) (hp : ∀ i, p.degreeOf i < m + r) :
    gridPolynomial (TrinomialSweep.reduce hr hn (gridCoeffs n p)) =
      gridReduce ((intTrinomial m).map (algebraMap ℤ R)) p := by
  refine TrinomialSweep.reduce_eq_gridReduce _ _ _ ?_ ?_ _ hp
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

variable {K : Type*} [Field K] {ζ : K}

/-- The full product used to form one trace block. This works in k+1
variables with no symmetry assumption and needs two forward sweeps. -/
theorem denseProduct (hm : 2 ≤ m) (hn : 2 * m - 1 ≤ n) (hζ : IsPrimitiveRoot ζ n)
    (P Q : MvPolynomial (Fin (k + 1)) K)
    (hp : ∀ i, P.degreeOf i < m) (hq : ∀ i, Q.degreeOf i < m) :
    gridPolynomial (TrinomialSweep.reduce (by omega : m - 1 < m)
      (by omega : m + (m - 1) ≤ n) (gridINTT ζ
        (gridNTT ζ (gridCoeffs n P) * gridNTT ζ (gridCoeffs n Q)))) =
      gridReduce ((intTrinomial m).map (algebraMap ℤ K)) (P * Q) := by
  have hs (i : Fin (k + 1)) : (P * Q).degreeOf i < m + (m - 1) := by
    apply (MvPolynomial.degreeOf_mul_le _ _ _).trans_lt
    have := hp i
    have := hq i
    omega
  rw [gridINTT_mul hζ _ _ (fun i => (hp i).trans_le (by omega))
    (fun i => (hq i).trans_le (by omega)) (fun i => (hs i).trans_le (by omega))]
  exact sweep_eq_gridReduce hm _ _ (P * Q) hs

variable {I J : Type*} [Fintype J]

/-- The table has one matrix per strictly increasing frequency pair.
A column is a digit and a first-coordinate index. -/
def pairTable (n : ℕ) (ζ : K) (Q : I → J → MvPolynomial (Fin 2) K)
    (ν : powersetCard (Fin n) 2) : Matrix I J K :=
  Matrix.of fun i j => gridNTT ζ (gridCoeffs n (Q i j)) (frequencyTuple ν)

/-- The transformed input slices carry no output-row index. -/
def pairSlices (n : ℕ) (ζ : K) (P : J → MvPolynomial (Fin 2) K)
    (ν : powersetCard (Fin n) 2) (j : J) : K :=
  gridNTT ζ (gridCoeffs n (P j)) (frequencyTuple ν)

/-- All columns are accumulated before the signed copy and single inverse
transform for each output. The matrix at ν uses only the vector at ν. -/
def pairApply (ζ : K) (T : powersetCard (Fin n) 2 → Matrix I J K)
    (x : powersetCard (Fin n) 2 → J → K) (i : I) : (Fin 2 → Fin n) → K :=
  gridINTT ζ (signedFrequencyExtension (fun ν => (T ν *ᵥ x ν) i))

theorem pairApply_eq_gridSumProducts (n : ℕ) (ζ : K)
    (P : J → MvPolynomial (Fin 2) K) (Q : I → J → MvPolynomial (Fin 2) K) (i : I) :
    pairApply ζ (pairTable n ζ Q) (pairSlices n ζ P) i =
      gridSumProducts ζ (fun j => gridCoeffs n (P j)) (fun j => gridCoeffs n (Q i j)) := by
  rw [pairApply, gridSumProducts]
  congr 2
  funext ν
  simp only [Matrix.mulVec, dotProduct, pairTable, pairSlices, Matrix.of_apply, Finset.sum_apply,
    compressedProducts]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem pairApply_coeffs (hm : 3 ≤ m) (hn : 2 * m - 3 ≤ n)
    (hζ : IsPrimitiveRoot ζ n) (P : J → MvPolynomial (Fin 2) K)
    (Q : I → J → MvPolynomial (Fin 2) K)
    (hp : ∀ j a, (P j).degreeOf a < m)
    (hq : ∀ i j a, (Q i j).degreeOf a ≤ m - 3)
    (ha : ∀ j (x : Fin 2 → K) (σ : Equiv.Perm (Fin 2)),
      MvPolynomial.aeval (x ∘ σ) (P j) = (Equiv.Perm.sign σ : ℤ) • MvPolynomial.aeval x (P j))
    (hz : ∀ j (x : Fin 2 → K), ¬Function.Injective x → MvPolynomial.aeval x (P j) = 0)
    (hs : ∀ i j (x : Fin 2 → K) (σ : Equiv.Perm (Fin 2)),
      MvPolynomial.aeval (x ∘ σ) (Q i j) = MvPolynomial.aeval x (Q i j)) (i : I) :
    pairApply ζ (pairTable n ζ Q) (pairSlices n ζ P) i =
      gridCoeffs n (∑ j, P j * Q i j) := by
  rw [pairApply_eq_gridSumProducts, gridSumProducts_eq_sum, gridCoeffs_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply gridProduct_of_aeval hζ _ _ (fun a => (hp j a).trans_le (by omega))
    (fun a => (hq i j a).trans_lt (by omega)) _ (ha j) (hz j) (hs i j)
  intro a
  apply (MvPolynomial.degreeOf_mul_le _ _ _).trans_lt
  have := hp j a
  have := hq i j a
  omega

theorem pairReduce_coeffs (hm : 3 ≤ m) (hn : 2 * m - 3 ≤ n)
    (P : J → MvPolynomial (Fin 2) K) (Q : I → J → MvPolynomial (Fin 2) K)
    (hp : ∀ j a, (P j).degreeOf a < m)
    (hq : ∀ i j a, (Q i j).degreeOf a ≤ m - 3) (i : I) :
    gridPolynomial (TrinomialSweep.reduce (by omega : m - 3 < m)
      (by omega : m + (m - 3) ≤ n) (gridCoeffs n (∑ j, P j * Q i j))) =
      gridReduce ((intTrinomial m).map (algebraMap ℤ K)) (∑ j, P j * Q i j) := by
  apply sweep_eq_gridReduce (by omega)
  intro a
  apply (MvPolynomial.degreeOf_sum_le _ _ _).trans_lt
  apply (Finset.sup_lt_iff (by omega : 0 < m + (m - 3))).mpr
  intro j _
  apply (MvPolynomial.degreeOf_mul_le _ _ _).trans_lt
  have := hp j a
  have := hq i j a
  omega

end RSF.OperationCost
