import Artifact.Support.Polynomial.GridReduceCoeff
import Artifact.Article.Arithmetic.SharpProductCode
import Artifact.Article.Arithmetic.TrinomialReductionWeights
import Artifact.Support.Analysis.MonomialCoeff
import Artifact.Support.Analysis.AlternantCoeff

/-! # Contributions to a distinguished coefficient of the reduced product -/

noncomputable section
namespace RSF.SharpProduct

open RSFBase Set Polynomial

variable {k m : ℕ} (hm : 2 * k^2 + k ≤ m)

/-- The reduction coefficient from a single exponent in the second input. -/
def reductionWeight (s r : Fin k) (t : Fin (m-k+1)) : ℤ :=
  ((X ^ (source s + t.val) : ℤ[X]) %ₘ intTrinomial m).coeff (target r)

theorem reductionWeight_code (s r : Fin k) (e : Bool) :
    reductionWeight (m := m) s r (code hm s r e) = weight e := by
  have h₁ := source_lt hm s
  have h₂ := offset_lt r e
  unfold source at h₁
  have hk := Fin.pos s
  have hm' : 2 ≤ m := by omega
  have hlt : offset r e + 1 < m := by omega
  rw [reductionWeight, source_add_code, X_pow_mod_intTrinomial_high hm' hlt,
    coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  cases e <;> norm_num [weight, target, offset]

include hm in
theorem code_of_reductionWeight_ne_zero (s r : Fin k) (t : Fin (m-k+1))
    (ht : reductionWeight (m := m) s r t ≠ 0) :
    ∃ e, code hm s r e = t := by
  have hl := source_lt hm s
  have h₀ := target_lt_source r s
  have hm' : 2 ≤ m := by unfold target at h₀; omega
  unfold reductionWeight at ht
  by_cases hb : source s + t.val < m
  · rw [X_pow_mod_intTrinomial_low hm' hb, coeff_X_pow, ite_eq_right (by omega)] at ht
    exact (ht rfl).elim
  let j := source s + t.val - m
  have hk := Fin.pos s
  have hj : j + 1 < m := by unfold j; omega
  have he : source s + t.val = m + j := by unfold j; omega
  rw [he, X_pow_mod_intTrinomial_high hm' hj, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow] at ht
  by_cases h₁ : target r = j + 1
  · refine ⟨true, Fin.ext ?_⟩
    have hc := source_add_code hm s r true
    simp only [target, offset, ↓reduceIte] at h₁ hc
    omega
  by_cases h₂ : target r = j
  · refine ⟨false, Fin.ext ?_⟩
    have hc := source_add_code hm s r false
    simp only [target, offset, Bool.false_eq_true, ↓reduceIte] at h₂ hc
    omega
  simp [h₁, h₂] at ht

variable (h : k ≤ m)

/-- Read off the polynomial coefficient at each coded tuple. -/
theorem coeff_word (p : Choices k) :
    MvPolynomial.coeff (gridExponent (word hm p))
      (monomialCombination h (input hm h)) = chosenSign p := by
  rw [← input_label hm h p]
  apply coeff_monomialCombination
  rw [label, Equiv.symm_apply_apply]
  exact word_mem_orbit hm p

/-- For each determinant permutation, the only nonzero contributions are
the 2^k encoded choices. Their signs have already been arranged to agree. -/
theorem sum_input_weight (σ : Equiv.Perm (Fin k)) :
    (∑ t : Fin k → Fin (m-k+1), ((Equiv.Perm.sign σ : ℤ) *
      MvPolynomial.coeff (gridExponent t)
        (monomialCombination h (input hm h))) *
      ∏ r, reductionWeight (m := m) (σ r) r (t r)) = 3 ^ k := by
  let f : (Fin k → Bool) ↪ (Fin k → Fin (m-k+1)) :=
    ⟨fun e => word hm (σ, e), word_bits_injective hm σ⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)), Finset.sum_map,
    ← sum_chosenSign_weight σ]
  · refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [f, Function.Embedding.coeFn_mk]
    rw [coeff_word]
    simp only [word, reductionWeight_code hm]
  · intro t _ ht
    apply mul_eq_zero_of_right
    by_contra hn
    have hall := Finset.prod_ne_zero_iff.mp hn
    choose e he using fun i => code_of_reductionWeight_ne_zero hm (σ i) i (t i)
      (hall i (Finset.mem_univ _))
    exact ht (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, funext he⟩)

/-- Use just one determinant in the first input. -/
def first (J : powersetCard (Fin m) k) : ℤ := if J = sourceLabel hm then 1 else 0

theorem sum_abs_first : (∑ J, |first hm J|) = 1 := by
  simp [first, apply_ite (abs : ℤ → ℤ)]

theorem first_expansion :
    alternantCombination h (first hm) =
      ∑ σ : Equiv.Perm (Fin k), MvPolynomial.monomial (alternantExponent (sourceLabel hm) σ)
        (Equiv.Perm.sign σ : ℤ) := by
  rw [alternantCombination_eq_sum, Fintype.sum_prod_type, Fintype.sum_eq_single (sourceLabel hm)]
  · simp [first]
  · intro J hJ
    simp [first, hJ]


/-- Every permutation contributes exactly 3^k at this increasing target tuple. -/
theorem coeff_target :
    MvPolynomial.coeff (alternantExponent (targetLabel hm) 1)
      (gridReduce (intTrinomial m) (alternantCombination h (first hm) *
        monomialCombination h (input hm h))) = (k.factorial : ℤ) * 3 ^ k := by
  rw [first_expansion, Finset.sum_mul, gridReduce_sum, MvPolynomial.coeff_sum]
  calc
    _ = ∑ _ : Equiv.Perm (Fin k), (3 : ℤ) ^ k := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [coeff_gridReduce_monomial_mul_box _ _ _ _ _ (degreeOf_monomialCombination_le h (input hm h))]
      simpa only [alternantExponent_apply, sourceLabel_apply, Equiv.Perm.one_apply,
        targetLabel_apply, reductionWeight] using sum_input_weight hm h σ
    _ = _ := by simp [Fintype.card_perm]

end RSF.SharpProduct

namespace RSF

open RSFBase Set SharpProduct

/-- The integer coefficient bound is attained as soon as the separated
intervals fit inside the exponent box. -/
theorem exists_sharp_product {k m : ℕ} (h : k ≤ m) (hm : 2 * k^2 + k ≤ m) :
    ∃ (v u : powersetCard (Fin m) k → ℤ) (J : powersetCard (Fin m) k),
      (∑ i, |v i|) = 1 ∧ (∀ i, |u i| ≤ 1) ∧ (∃ i, |u i| = 1) ∧
      MvPolynomial.coeff (alternantExponent J 1)
        (gridReduce (intTrinomial m) (alternantCombination h v * monomialCombination h u)) =
          (k.factorial : ℤ) * 3 ^ k :=
  ⟨first hm, input hm h, targetLabel hm, sum_abs_first hm, abs_input_le hm h,
    exists_abs_input_eq hm h, coeff_target hm h⟩

end RSF
