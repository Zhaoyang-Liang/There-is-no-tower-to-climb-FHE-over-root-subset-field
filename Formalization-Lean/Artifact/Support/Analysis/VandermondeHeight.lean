import Artifact.Support.Analysis.CoefficientHeight
import Artifact.Support.Analysis.AlternantCoeff
import Artifact.Support.Analysis.MonomialCoeff
import Artifact.Support.LinearAlgebra.VandermondeDegree
import Mathlib.Algebra.Ring.GeomSum

/-! # Maximum coefficient bounds for exact division by a Vandermonde determinant -/

namespace RSFBase
open MvPolynomial Matrix Set

variable {ι : Type*} {k m : ℕ} {B : ℤ}

/-- Shifting every exponent by a fixed power preserves an absolute bound. -/
theorem abs_coeff_X_pow_mul_le_of_bound {P : MvPolynomial ι ℤ}
    (hP : ∀ d, |coeff d P| ≤ B) (i : ι) (n : ℕ) (d : ι →₀ ℕ) :
    |coeff d (X i ^ n * P)| ≤ B := by
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  split
  · rw [one_mul]
    exact hP _
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hP 0)

/-- The finite geometric sum telescopes to two boundary copies. At an
exponent shifted by m in variable i, the second copy vanishes. -/
theorem abs_coeff_le_of_X_sub_X_mul (P : MvPolynomial ι ℤ) {i j : ι}
    (hij : i ≠ j) (hdeg : degreeOf i P < m)
    (hB : ∀ d, |coeff d ((X i - X j) * P)| ≤ B) (d : ι →₀ ℕ) :
    |coeff d P| ≤ (m : ℤ) * B := by
  let e := Finsupp.single i m + d
  have hi : coeff e (X i ^ m * P) = coeff d P := by
    dsimp only [e]
    rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  have hj : coeff e (X j ^ m * P) = 0 := by
    by_contra h
    have hle := le_degreeOf_of_mem_support i (mem_support_iff.mpr h)
    rw [mul_comm, degreeOf_mul_X_pow_of_ne m hij] at hle
    have he : m ≤ e i := by simp [e]
    exact (he.trans hle).not_gt hdeg
  have hsum : |coeff e (∑ a ∈ Finset.range m,
      X i ^ a * X j ^ (m - 1 - a) * ((X i - X j) * P))| ≤ (m : ℤ) * B := by
    rw [coeff_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range m, B := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [mul_assoc]
        exact abs_coeff_X_pow_mul_le_of_bound
          (abs_coeff_X_pow_mul_le_of_bound hB j (m - 1 - a)) i a e
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.sum_mul, ← mul_assoc, geom_sum₂_mul, sub_mul, coeff_sub, hi, hj, sub_zero] at hsum
  exact hsum

/-- Remove any subset of the Vandermonde factors. The individual degree
bound holds for every intermediate quotient. -/
theorem abs_coeff_le_of_vandermonde_prod_mul (h : k ≤ m) (P : MvPolynomial (Fin k) ℤ)
    (hP : ∀ i, degreeOf i P ≤ m - k)
    {s : Finset (Fin k × Fin k)} (hs : s ⊆ vandermondePairs k)
    (hB : ∀ d, |coeff d ((∏ a ∈ s, (X a.2 - X a.1)) * P)| ≤ B)
    (d : Fin k →₀ ℕ) : |coeff d P| ≤ (m : ℤ) ^ s.card * B := by
  induction s using Finset.induction_on generalizing B with
  | empty => simpa using hB d
  | @insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.mp hs
    let Q := (∏ b ∈ s, (X b.2 - X b.1)) * P
    have hQ : degreeOf a.2 Q < m := by
      have hb : degreeOf a.2 Q ≤ m - 1 := degreeOf_vandermonde_prod_mul_le h P hP hs' _
      have hk := a.2.isLt
      omega
    rw [Finset.prod_insert ha, mul_assoc] at hB
    have hstep := abs_coeff_le_of_X_sub_X_mul Q (mem_vandermondePairs.mp ha').ne' hQ hB
    rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc]
    exact ih hs' hstep

theorem abs_coeff_le_of_vandermonde_mul (h : k ≤ m) (P : MvPolynomial (Fin k) ℤ)
    (hP : ∀ i, degreeOf i P ≤ m - k)
    (hB : ∀ d, |coeff d ((vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det * P)| ≤ B)
    (d : Fin k →₀ ℕ) : |coeff d P| ≤ (m : ℤ) ^ k.choose 2 * B := by
  rw [← prod_vandermondePairs] at hB
  simpa only [card_vandermondePairs] using abs_coeff_le_of_vandermonde_prod_mul h P hP
    (Finset.Subset.refl (vandermondePairs k)) hB d

theorem abs_coeff_alternantCombination_le_height (h : k ≤ m)
    (v : powersetCard (Fin m) k → ℤ) (d : Fin k →₀ ℕ) :
    |coeff d (alternantCombination h v)| ≤ coefficientHeight v := by
  by_cases hd : d ∈ (alternantCombination h v).support
  · obtain ⟨J, _, σ, rfl⟩ := (mem_support_alternantCombination_iff h v d).mp hd
    rw [coeff_alternantCombination]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simpa [hs] using abs_le_coefficientHeight v J
  · rw [notMem_support_iff.mp hd, abs_zero]
    exact coefficientHeight_nonneg _

/-- A bound on the expanded alternating product controls the symmetric
coordinate vector. Read one canonical exponent from every orbit. -/
theorem coefficientHeight_le_of_vandermonde_bound (h : k ≤ m)
    (u : powersetCard (Fin m) k → ℤ)
    (hB : ∀ d, |coeff d ((vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det *
      monomialCombination h u)| ≤ B) :
    coefficientHeight u ≤ (m : ℤ) ^ k.choose 2 * B := by
  have hB' := (abs_nonneg _).trans (hB 0)
  refine coefficientHeight_le (mul_nonneg (pow_nonneg (Int.natCast_nonneg m) _) hB') fun J => ?_
  let d := Finsupp.equivFunOnFinite.symm fun i => ((tupleSubsetEquiv h).symm J i).val
  have hd : coeff d (monomialCombination h u) = u J :=
    coeff_monomialCombination h u J (self_mem_exponentOrbit _)
  rw [← hd]
  exact abs_coeff_le_of_vandermonde_mul h _ (degreeOf_monomialCombination_le h u) hB d

/-- Recover the height of the symmetric coordinate vector from signed
alternant coordinates with one factor m for each unordered pair. -/
theorem coefficientHeight_le_of_vandermonde_mul (h : k ≤ m)
    (u v : powersetCard (Fin m) k → ℤ)
    (he : (vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det *
      monomialCombination h u = alternantCombination h v) :
    coefficientHeight u ≤ (m : ℤ) ^ k.choose 2 * coefficientHeight v := by
  apply coefficientHeight_le_of_vandermonde_bound h
  rw [he]
  exact abs_coeff_alternantCombination_le_height h v

end RSFBase
