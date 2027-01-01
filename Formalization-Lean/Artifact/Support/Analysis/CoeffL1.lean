import Artifact.Support.Analysis.MonomialCoeff
import Artifact.Support.Analysis.AlternantCoeff

/-! # Absolute coefficient sums and the change from monomial to Schur coordinates -/

noncomputable section
namespace RSFBase
open MvPolynomial Set

section
variable {ι : Type*}

/-- The sum of absolute values of the integer coefficients. -/
def coeffL1 (P : MvPolynomial ι ℤ) : ℤ := ∑ d ∈ P.support, |coeff d P|

theorem coeffL1_nonneg (P : MvPolynomial ι ℤ) : 0 ≤ coeffL1 P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp] theorem coeffL1_neg (P : MvPolynomial ι ℤ) : coeffL1 (-P) = coeffL1 P := by
  simp [coeffL1]

theorem coeffL1_eq_sum (P : MvPolynomial ι ℤ) {s : Finset (ι →₀ ℕ)}
    (hs : P.support ⊆ s) : coeffL1 P = ∑ d ∈ s, |coeff d P| := by
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [notMem_support_iff.mp hd, abs_zero]

theorem sum_abs_coeff_le (P : MvPolynomial ι ℤ) (s : Finset (ι →₀ ℕ)) :
    (∑ d ∈ s, |coeff d P|) ≤ coeffL1 P := by
  classical
  rw [coeffL1_eq_sum P (Finset.subset_union_left (s₂ := s))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => abs_nonneg _)

@[simp] theorem coeffL1_monomial (d : ι →₀ ℕ) (c : ℤ) :
    coeffL1 (monomial d c) = |c| := by
  classical
  rw [coeffL1_eq_sum _ support_monomial_subset]
  simp

/-- Distinct monomials cannot cancel. -/
theorem coeffL1_sum_monomial_of_injective {κ : Type*} [Fintype κ]
    (d : κ → ι →₀ ℕ) (hd : Function.Injective d) (a : κ → ℤ) :
    coeffL1 (∑ i, monomial (d i) (a i)) = ∑ i, |a i| := by
  classical
  have hs : (∑ i, monomial (d i) (a i)).support ⊆ Finset.univ.image d := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := Finset.mem_biUnion.mp (support_sum ht)
    exact Finset.mem_image.mpr ⟨i, hi, (Finset.mem_singleton.mp (support_monomial_subset hti)).symm⟩
  rw [coeffL1_eq_sum _ hs, Finset.sum_image hd.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_sum, Fintype.sum_eq_single i, coeff_monomial, ite_eq_left rfl]
  intro j hj
  rw [coeff_monomial, ite_eq_right fun e => hj (hd e)]

theorem coeffL1_sum_le {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    coeffL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1 (f i) := by
  unfold coeffL1
  simp_rw [coeff_sum]
  refine (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => sum_abs_coeff_le _ _

theorem coeffL1_mul_le (P Q : MvPolynomial ι ℤ) :
    coeffL1 (P * Q) ≤ coeffL1 P * coeffL1 Q := by
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul]
  refine (coeffL1_sum_le _ _).trans ?_
  conv_rhs => rw [coeffL1, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine (coeffL1_sum_le _ _).trans ?_
  conv_rhs => rw [coeffL1, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [monomial_mul_monomial, coeffL1_monomial, abs_mul]

@[simp] theorem coeffL1_C_mul (c : ℤ) (P : MvPolynomial ι ℤ) :
    coeffL1 (C c * P) = |c| * coeffL1 P := by
  rw [coeffL1_eq_sum _ (show (C c * P).support ⊆ P.support by
    rw [← smul_eq_C_mul]; exact support_smul), coeffL1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, abs_mul]

@[simp] theorem coeffL1_prod_X_pow [Fintype ι] (d : ι → ℕ) :
    coeffL1 (∏ i, (X i : MvPolynomial ι ℤ) ^ d i) = 1 := by
  classical
  have he : (∏ i, (X i : MvPolynomial ι ℤ) ^ d i) =
      monomial (Finsupp.equivFunOnFinite.symm d) 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    simp
  rw [he, coeffL1_monomial, abs_one]

end

variable {k m : ℕ}

theorem coeffL1_monomialSymmValue_le (a : Fin k → ℕ) :
    coeffL1 (monomialSymmValue a (X : Fin k → MvPolynomial (Fin k) ℤ)) ≤ k.factorial := by
  rw [monomialSymmValue]
  refine (coeffL1_sum_le _ _).trans ?_
  simp only [coeffL1_prod_X_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_exponentOrbit_le a

/-- Every term of the Vandermonde determinant has absolute coefficient one. -/
theorem coeffL1_vandermonde_le (k : ℕ) :
    coeffL1 (Matrix.vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det ≤ k.factorial := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine (coeffL1_sum_le _ _).trans ?_
  calc
    _ = ∑ _ : Equiv.Perm (Fin k), (1 : ℤ) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      have he : ∏ i, ((Matrix.vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).transpose)
          (σ i) i = ∏ i, (X i : MvPolynomial (Fin k) ℤ) ^ (σ i).val := rfl
      rw [he]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ ≤ (k.factorial : ℤ) := by simp [Fintype.card_perm]

variable (h : k ≤ m) (u v : powersetCard (Fin m) k → ℤ)

theorem coeffL1_monomialCombination_le :
    coeffL1 (monomialCombination h u) ≤ (k.factorial : ℤ) * ∑ J, |u J| := by
  rw [monomialCombination, Finset.mul_sum]
  refine (coeffL1_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [coeffL1_C_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (coeffL1_monomialSymmValue_le _) (abs_nonneg _)

/-- All permutations of each determinant survive with distinct exponents. -/
theorem coeffL1_alternantCombination :
    coeffL1 (alternantCombination h v) = (k.factorial : ℤ) * ∑ J, |v J| := by
  rw [alternantCombination_eq_sum,
    coeffL1_sum_monomial_of_injective _ alternantExponent_injective, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  calc
    _ = ∑ _ : Equiv.Perm (Fin k), |v J| := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    _ = _ := by simp [Fintype.card_perm]

/-- The forward change of basis increases the absolute coefficient sum by
at most k!, uniformly in the degree bound. -/
theorem sum_abs_change_le (hpoly :
    (Matrix.vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det * monomialCombination h u =
      alternantCombination h v) :
    (∑ J, |v J|) ≤ (k.factorial : ℤ) * ∑ J, |u J| := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.factorial_pos k) : (0 : ℤ) < _)
  rw [← coeffL1_alternantCombination h, ← hpoly]
  exact (coeffL1_mul_le _ _).trans (mul_le_mul (coeffL1_vandermonde_le k)
    (coeffL1_monomialCombination_le h u) (coeffL1_nonneg _) (by positivity))

end RSFBase
