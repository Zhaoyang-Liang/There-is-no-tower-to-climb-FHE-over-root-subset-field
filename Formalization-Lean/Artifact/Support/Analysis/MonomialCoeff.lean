import Artifact.Support.Analysis.MonomialRow
import Artifact.Support.Analysis.CoeffNorm

/-! # Coefficients and squared coefficient norm of monomial symmetric combinations -/

noncomputable section
namespace RSFBase
open MvPolynomial Set

variable {k m : ℕ}
section
variable {R : Type*} [CommRing R]
variable (h : k ≤ m) (u : powersetCard (Fin m) k → R)

/-- From coordinates indexed by the shifted subsets to a symmetric polynomial. -/
def monomialCombination : MvPolynomial (Fin k) R :=
  ∑ J, C (u J) * monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) X

theorem aeval_monomialCombination (x : Fin k → R) :
    aeval x (monomialCombination h u) =
      ∑ J, u J * monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) x := by
  simp only [monomialCombination, map_sum, map_mul, aeval_C, aeval_monomialSymmValue]
  rfl

theorem monomialCombination_isSymmetric : (monomialCombination h u).IsSymmetric := by
  intro σ
  have hr (a : Fin k → ℕ) :
      rename σ (monomialSymmValue a (X : Fin k → MvPolynomial (Fin k) R)) =
        monomialSymmValue a (X ∘ σ) := by
    simp [monomialSymmValue]
  simp only [monomialCombination, map_sum, map_mul, rename_C, hr, monomialSymmValue_comp]

/-- The coefficient formula also applies to exponents outside the rectangle. -/
theorem coeff_monomialCombination_sum (d : Fin k →₀ ℕ) :
    coeff d (monomialCombination h u) = ∑ J,
      if (d : Fin k → ℕ) ∈ exponentOrbit (fun i => ((tupleSubsetEquiv h).symm J i).val)
      then u J else 0 := by
  simp only [monomialCombination, coeff_sum, coeff_C_mul, coeff_monomialSymmValue,
    mul_ite, mul_one, mul_zero]

/-- Every distinct arrangement of the same exponent tuple gets the same coordinate. -/
theorem coeff_monomialCombination (J : powersetCard (Fin m) k) {d : Fin k →₀ ℕ}
    (hd : (d : Fin k → ℕ) ∈ exponentOrbit (fun i => ((tupleSubsetEquiv h).symm J i).val)) :
    coeff d (monomialCombination h u) = u J := by
  rw [coeff_monomialCombination_sum, Finset.sum_eq_single_of_mem J (Finset.mem_univ _),
    ite_eq_left hd]
  intro K _ hK
  exact ite_eq_right fun h' =>
    hK ((tupleSubsetEquiv h).symm.injective (rectTuple_eq_of_mem_exponentOrbit h' hd))

/-- The support is the union of the orbits of precisely the nonzero coordinates. -/
theorem mem_support_monomialCombination_iff (d : Fin k →₀ ℕ) :
    d ∈ (monomialCombination h u).support ↔ ∃ J, u J ≠ 0 ∧
      (d : Fin k → ℕ) ∈ exponentOrbit (fun i => ((tupleSubsetEquiv h).symm J i).val) := by
  rw [mem_support_iff]
  constructor
  · intro hn
    by_contra he
    apply hn
    rw [coeff_monomialCombination_sum]
    refine Finset.sum_eq_zero fun J _ => ?_
    split
    · exact by_contradiction fun hu => he ⟨J, hu, by assumption⟩
    · rfl
  · rintro ⟨J, hu, hd⟩
    rwa [coeff_monomialCombination h u J hd]

theorem degreeOf_monomialCombination_le (i : Fin k) :
    degreeOf i (monomialCombination h u) ≤ m - k := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨J, _, hJ⟩ := (mem_support_monomialCombination_iff h u d).mp hd
  obtain ⟨σ, hσ⟩ := mem_exponentOrbit.mp hJ
  change d i ≤ m - k
  rw [show d i = ((tupleSubsetEquiv h).symm J (σ i)).val from congrFun hσ i]
  exact Nat.le_of_lt_succ ((tupleSubsetEquiv h).symm J (σ i)).isLt

end

variable (h : k ≤ m) (u : powersetCard (Fin m) k → ℂ)

/-- A coordinate contributes once for each distinct exponent tuple in its orbit.
Coordinates with repeated exponents may contribute fewer than k! copies. -/
theorem coeffNormSq_monomialCombination :
    coeffNormSq (monomialCombination h u) =
      ∑ J, ((exponentOrbit (fun i => ((tupleSubsetEquiv h).symm J i).val)).card : ℝ) *
        ‖u J‖ ^ 2 := by
  let orb (J : powersetCard (Fin m) k) :=
    exponentOrbit (fun i => ((tupleSubsetEquiv h).symm J i).val)
  let inds (J : powersetCard (Fin m) k) :=
    (orb J).map Finsupp.equivFunOnFinite.symm.toEmbedding
  have hmem (d : Fin k →₀ ℕ) (J) : d ∈ inds J ↔ (d : Fin k → ℕ) ∈ orb J := by
    simp only [inds, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.symm_apply_eq]
    simp
    rfl
  have hd : (↑(Finset.univ : Finset (powersetCard (Fin m) k)) : Set _).PairwiseDisjoint inds := by
    intro J _ K _ hne
    apply Finset.disjoint_left.mpr
    intro d hJ hK
    exact hne ((tupleSubsetEquiv h).symm.injective
      (rectTuple_eq_of_mem_exponentOrbit ((hmem d J).mp hJ) ((hmem d K).mp hK)))
  have hs : (monomialCombination h u).support ⊆ Finset.univ.biUnion inds := by
    intro d hd
    obtain ⟨J, _, hJ⟩ := (mem_support_monomialCombination_iff h u d).mp hd
    exact Finset.mem_biUnion.mpr ⟨J, Finset.mem_univ _, (hmem d J).mpr hJ⟩
  rw [coeffNormSq, Finset.sum_subset hs, Finset.sum_biUnion hd]
  · refine Finset.sum_congr rfl fun J _ => ?_
    calc
      _ = ∑ _d ∈ inds J, ‖u J‖ ^ 2 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [coeff_monomialCombination h u J ((hmem d J).mp hd)]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_map]
  · intro d _ hd
    have hz := not_ne_iff.mp (mt mem_support_iff.mpr hd)
    simp [hz]

theorem le_coeffNormSq_monomialCombination :
    (∑ J, ‖u J‖ ^ 2) ≤ coeffNormSq (monomialCombination h u) := by
  rw [coeffNormSq_monomialCombination]
  refine Finset.sum_le_sum fun J _ => ?_
  apply le_mul_of_one_le_left (sq_nonneg _)
  exact_mod_cast Finset.one_le_card.mpr
    ⟨_, self_mem_exponentOrbit (fun i => ((tupleSubsetEquiv h).symm J i).val)⟩

theorem coeffNormSq_monomialCombination_le :
    coeffNormSq (monomialCombination h u) ≤ (k.factorial : ℝ) * ∑ J, ‖u J‖ ^ 2 := by
  rw [coeffNormSq_monomialCombination, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast card_exponentOrbit_le (fun i => ((tupleSubsetEquiv h).symm J i).val)

end RSFBase
