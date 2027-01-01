import Artifact.Support.LinearAlgebra.SchurPolynomial
import Artifact.Support.Analysis.CoeffNorm
import Mathlib.Data.Fintype.Perm

/-! # Coefficients of a linear combination of alternants

Sorting the exponents recovers the column subset. Its entries are distinct,
so the ordering recovers the permutation and hence the determinant sign.
-/

noncomputable section
namespace RSFBase

open MvPolynomial
open Set.powersetCard

variable {k m : ℕ}

/-- The exponent vector of the determinant term for columns J and permutation σ. -/
def alternantExponent (J : Set.powersetCard (Fin m) k) (σ : Equiv.Perm (Fin k)) :
    Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (ofFinEmbEquiv.symm J (σ i)).val

@[simp] theorem alternantExponent_apply (J : Set.powersetCard (Fin m) k)
    (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    alternantExponent J σ i = (ofFinEmbEquiv.symm J (σ i)).val := rfl

/-- Distinct pairs of a column subset and a permutation give distinct monomials. -/
theorem alternantExponent_injective :
    Function.Injective (fun p : Set.powersetCard (Fin m) k × Equiv.Perm (Fin k) =>
      alternantExponent p.1 p.2) := by
  rintro ⟨J, σ⟩ ⟨L, τ⟩ h
  have he : ofFinEmbEquiv.symm J ∘ σ = ofFinEmbEquiv.symm L ∘ τ :=
    funext fun i => Fin.ext (DFunLike.congr_fun h i)
  have he' := congrArg Set.range he
  rw [σ.surjective.range_comp, τ.surjective.range_comp] at he'
  have hJL : J = L := by
    apply SetLike.ext
    intro x
    rw [← mem_range_ofFinEmbEquiv_symm_iff_mem, ← mem_range_ofFinEmbEquiv_symm_iff_mem, he']
  subst L
  exact Prod.ext rfl (Equiv.ext fun i => (ofFinEmbEquiv.symm J).injective (congrFun he i))

section
variable {R : Type*} [CommRing R]
variable (h : k ≤ m) (u : Set.powersetCard (Fin m) k → R)

/-- The alternants use the same shifted exponents as the Schur determinant formula. -/
def alternantCombination : MvPolynomial (Fin k) R :=
  ∑ J, C (u J) * alternant (fun i => ((tupleSubsetEquiv h).symm J i).val + i.val) X

/-- The determinant expansion, with each row matched to its permuted column. -/
theorem alternantCombination_eq_sum :
    alternantCombination h u =
      ∑ p : Set.powersetCard (Fin m) k × Equiv.Perm (Fin k),
        monomial (alternantExponent p.1 p.2) ((Equiv.Perm.sign p.2 : ℤ) • u p.1) := by
  rw [alternantCombination, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [alternant, ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he (i : Fin k) :
      ((tupleSubsetEquiv h).symm J (σ i)).val + (σ i).val = alternantExponent J σ i := by
    rw [← tupleSubsetEquiv_column h, Equiv.apply_symm_apply, alternantExponent_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, he]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

/-- The coefficient of a permuted exponent vector is the corresponding input, with sign. -/
theorem coeff_alternantCombination (J : Set.powersetCard (Fin m) k) (σ : Equiv.Perm (Fin k)) :
    coeff (alternantExponent J σ) (alternantCombination h u) =
      (Equiv.Perm.sign σ : ℤ) • u J := by
  rw [alternantCombination_eq_sum, coeff_sum, Fintype.sum_eq_single (J, σ)]
  · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
  · intro p hp
    rw [coeff_monomial, ite_eq_right (fun he => hp (alternantExponent_injective he))]

/-- Reading the sorted exponent vector recovers u J with no sign change. -/
theorem coeff_alternantCombination_sorted (J : Set.powersetCard (Fin m) k) :
    coeff (alternantExponent J 1) (alternantCombination h u) = u J := by
  simp [coeff_alternantCombination]

/-- All remaining coefficients vanish. -/
theorem coeff_alternantCombination_eq_zero (d : Fin k →₀ ℕ)
    (hd : ∀ J : Set.powersetCard (Fin m) k, ∀ σ, alternantExponent J σ ≠ d) :
    coeff d (alternantCombination h u) = 0 := by
  rw [alternantCombination_eq_sum, coeff_sum]
  exact Finset.sum_eq_zero fun p _ => (coeff_monomial _ _ _).trans (ite_eq_right (hd p.1 p.2))

/-- Exactly the permutations of columns with nonzero input occur in the support. -/
theorem mem_support_alternantCombination_iff (d : Fin k →₀ ℕ) :
    d ∈ (alternantCombination h u).support ↔ ∃ J, u J ≠ 0 ∧
      ∃ σ, alternantExponent J σ = d := by
  rw [mem_support_iff]
  constructor
  · intro hd
    by_cases hx : ∃ J : Set.powersetCard (Fin m) k, ∃ σ, alternantExponent J σ = d
    · obtain ⟨J, σ, rfl⟩ := hx
      refine ⟨J, ?_, σ, rfl⟩
      intro hj
      exact hd (by simp [coeff_alternantCombination, hj])
    · push Not at hx
      exact (hd (coeff_alternantCombination_eq_zero h u d hx)).elim
  · rintro ⟨J, hu, σ, rfl⟩
    rw [coeff_alternantCombination]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using hu

theorem degreeOf_alternantCombination_lt (i : Fin k) :
    degreeOf i (alternantCombination h u) < m := by
  apply (degreeOf_lt_iff (lt_of_lt_of_le (Fin.pos i) h)).mpr
  intro d hd
  obtain ⟨J, _, σ, rfl⟩ := (mem_support_alternantCombination_iff h u d).mp hd
  exact (ofFinEmbEquiv.symm J (σ i)).isLt

theorem aeval_alternantCombination (x : Fin k → R) :
    aeval x (alternantCombination h u) =
      ∑ J, u J * alternant (fun i => ((tupleSubsetEquiv h).symm J i).val + i.val) x := by
  rw [alternantCombination, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, aeval_C, Algebra.algebraMap_self_apply, alternant, AlgHom.map_det,
    AlgHom.mapMatrix_apply, alternant]
  congr 2
  ext i j
  simp

end

variable (h : k ≤ m) (u : Set.powersetCard (Fin m) k → ℂ)

/-- An injective family of exponents yields an orthogonal family of monomials. -/
theorem coeffNormSq_sum_monomial_of_injective {ι κ : Type*} [Fintype κ] (d : κ → ι →₀ ℕ)
    (hd : Function.Injective d) (a : κ → ℂ) :
    coeffNormSq (∑ i, monomial (d i) (a i)) = ∑ i, ‖a i‖ ^ 2 := by
  rw [coeffNormSq_sum_of_disjoint]
  · simp only [coeffNormSq_monomial]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hei hej
    have hi := Finset.mem_singleton.mp (support_monomial_subset hei)
    have hj := Finset.mem_singleton.mp (support_monomial_subset hej)
    exact hij (hd (hi.symm.trans hj))

/-- Every input occurs exactly k! times up to sign, including the case k = 0. -/
theorem coeffNormSq_alternantCombination :
    coeffNormSq (alternantCombination h u) = (k.factorial : ℝ) * ∑ J, ‖u J‖ ^ 2 := by
  rw [alternantCombination_eq_sum,
    coeffNormSq_sum_monomial_of_injective _ alternantExponent_injective, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  calc
    _ = ∑ _ : Equiv.Perm (Fin k), ‖u J‖ ^ 2 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    _ = _ := by simp [Fintype.card_perm]

end RSFBase
