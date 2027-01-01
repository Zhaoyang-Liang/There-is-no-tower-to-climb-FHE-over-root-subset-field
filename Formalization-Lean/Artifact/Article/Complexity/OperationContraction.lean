import Artifact.Article.Complexity.OperationPair
import Artifact.Article.Complexity.OperationSlices

/-! # Frequency-pair application equals the integer triple contraction modulo a prime -/

noncomputable section
namespace RSF.OperationCost
open RSFBase Set Matrix MvPolynomial

variable {m n : ℕ} {K : Type*} [Field K] {B ι : Type*} [Fintype B] [Fintype ι]

/-- The offline matrices have m rows and one column for each digit and
first-variable coefficient. -/
def triplePairTable (n : ℕ) (ζ : K) (hm : 3 ≤ m)
    (L : B → Matrix (Fin m) (Fin m) ℤ) (W : B → ι → powersetCard (Fin m) 3 → ℤ) :
    powersetCard (Fin n) 2 → Matrix (Fin m) (ι × Fin m) K :=
  pairTable n ζ (fun i j => MvPolynomial.map (algebraMap ℤ K) (keySlice hm L W i j))

/-- One forward transform per digit and first-variable coefficient. -/
def triplePairInput (n : ℕ) (ζ : K) (d : ι → powersetCard (Fin m) 3 → ℤ) :
    powersetCard (Fin n) 2 → ι × Fin m → K :=
  pairSlices n ζ (fun j => MvPolynomial.map (algebraMap ℤ K) (digitSlice d j))

/-- For each output row, accumulate the transformed slices over columns,
copy signs, invert once and visit m−3 high coefficients on each line. -/
def triplePairArray (hm : 3 ≤ m) (hn : 2 * m - 3 ≤ n) (ζ : K)
    (T : powersetCard (Fin n) 2 → Matrix (Fin m) (ι × Fin m) K)
    (x : powersetCard (Fin n) 2 → ι × Fin m → K) (i : Fin m) : (Fin 2 → Fin n) → K :=
  TrinomialSweep.reduce (by omega : m - 3 < m) (by omega : m + (m - 3) ≤ n)
    (pairApply ζ T x i)

variable (hm : 3 ≤ m) (hn : 2 * m - 3 ≤ n) (ζ : K)
  (L : B → Matrix (Fin m) (Fin m) ℤ)
  (W : B → ι → powersetCard (Fin m) 3 → ℤ)
  (d : ι → powersetCard (Fin m) 3 → ℤ)

theorem triplePairArray_polynomial (hζ : IsPrimitiveRoot ζ n) (i : Fin m) :
    gridPolynomial (triplePairArray hm hn ζ (triplePairTable n ζ hm L W)
      (triplePairInput n ζ d) i) =
    MvPolynomial.map (algebraMap ℤ K) (gridReduce (intTrinomial m)
      (∑ j : ι × Fin m, digitSlice d j * keySlice hm L W i j)) := by
  let P := fun j => MvPolynomial.map (algebraMap ℤ K) (digitSlice d j)
  let Q := fun i j => MvPolynomial.map (algebraMap ℤ K) (keySlice hm L W i j)
  have hm2 : 2 ≤ m := by omega
  have he (j : ι × Fin m) :
      P j = alternantCombination hm2 ((algebraMap ℤ K) ∘ digitPairs d j) := by
    unfold P
    rw [digitSlice_eq hm2, map_alternantCombination]
  have hp (j : ι × Fin m) (a : Fin 2) : (P j).degreeOf a < m := by
    rw [he]
    exact degreeOf_alternantCombination_lt hm2 _ _
  have hq (i : Fin m) (j : ι × Fin m) (a : Fin 2) : (Q i j).degreeOf a ≤ m - 3 :=
    keySlice_degree hm L W i j a
  have ha (j : ι × Fin m) (x : Fin 2 → K) (σ : Equiv.Perm (Fin 2)) :
      aeval (x ∘ σ) (P j) = (Equiv.Perm.sign σ : ℤ) • aeval x (P j) := by
    rw [he]
    exact aeval_alternantCombination_perm hm2 _ x σ
  have hz (j : ι × Fin m) (x : Fin 2 → K) (hx : ¬Function.Injective x) :
      aeval x (P j) = 0 := by
    rw [he]
    exact aeval_alternantCombination_repeated hm2 _ x hx
  have hs (i : Fin m) (j : ι × Fin m) (x : Fin 2 → K) (σ : Equiv.Perm (Fin 2)) :
      aeval (x ∘ σ) (Q i j) = aeval x (Q i j) := keySlice_perm hm L W i j x σ
  rw [triplePairArray, triplePairTable, triplePairInput,
    pairApply_coeffs hm hn hζ P Q hp hq ha hz hs,
    pairReduce_coeffs hm hn P Q hp hq, ← gridReduceOver_map_int (intTrinomial_monic hm2),
    map_sum]
  simp only [map_mul, P, Q]

private theorem readPadded (hmn : m ≤ n) (u : (Fin 2 → Fin n) → K) (x : Fin 2 → Fin m) :
    gridCoeffs m (gridPolynomial u) x = u (Fin.castLE hmn ∘ x) :=
  congrFun (gridCoeffs_gridPolynomial u) (Fin.castLE hmn ∘ x)

/-- The online matrix-vector calculation returns every coefficient of H
in the field. It can therefore supply all three reads in the signed
coefficient formula. -/
theorem triplePairArray_eq_contractTriple (hζ : IsPrimitiveRoot ζ n) (x : Fin 3 → Fin m) :
    triplePairArray hm hn ζ (triplePairTable n ζ hm L W) (triplePairInput n ζ d)
      (x 0) (Fin.castLE (by omega : m ≤ n) ∘ Fin.tail x) =
    (algebraMap ℤ K) (contractTriple (intTrinomial m) hm L W d x) := by
  rw [← readPadded _ (triplePairArray hm hn ζ _ _ _),
    triplePairArray_polynomial hm hn ζ L W d hζ, contractTriple_eq_sum,
    gridCoeffs, gridCoeffs, coeff_map]

theorem triplePairArray_signed (hζ : IsPrimitiveRoot ζ n) (a b c : Fin m) :
    let H := fun x : Fin 3 → Fin m =>
      triplePairArray hm hn ζ (triplePairTable n ζ hm L W) (triplePairInput n ζ d)
        (x 0) (Fin.castLE (by omega : m ≤ n) ∘ Fin.tail x)
    H ![a,b,c] - H ![b,a,c] + H ![c,a,b] =
      (algebraMap ℤ K) (gridCoeffs m (gridReduce (intTrinomial m) (∑ r, ∑ z,
        alternantCombination hm ((additiveCompound 3 (L z)) *ᵥ d r) *
          monomialCombination hm (W z r))) ![a,b,c]) := by
  intro H
  have he (x : Fin 3 → Fin m) :
      H x = (algebraMap ℤ K) (contractTriple (intTrinomial m) hm L W d x) :=
    triplePairArray_eq_contractTriple hm hn ζ L W d hζ x
  rw [he, he, he, contractTriple_coeff, map_add, map_sub]

end RSF.OperationCost
