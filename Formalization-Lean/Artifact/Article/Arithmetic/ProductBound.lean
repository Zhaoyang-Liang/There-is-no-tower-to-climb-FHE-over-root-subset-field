import Artifact.Article.Arithmetic.IntegralArithmetic
import Artifact.Article.Arithmetic.TrinomialProductBound
import Artifact.Article.Arithmetic.SharpProduct
import Artifact.Support.Analysis.CoefficientHeight

/-! # Sharp bounds for the Schur coefficients of products in the integral bases -/

namespace RSF
open Module Set RSFBase RootSubsetFields MvPolynomial

variable {m k : ℕ} {R : Type*} [CommRing R] {h : k ≤ m}
variable {B S : Basis (powersetCard (Fin m) k) ℤ R}

theorem product_coeff_bound (hm : 2 ≤ m) (h : k ≤ m) (v u : powersetCard (Fin m) k → ℤ)
    (d : Fin k →₀ ℕ) :
    |coeff d (gridReduce (intTrinomial m)
      (alternantCombination h v * monomialCombination h u))| ≤
      (k.factorial : ℤ) * 3 ^ k * (∑ J, |v J|) * coefficientHeight u := by
  have hu (t : Fin k →₀ ℕ) : |coeff t (monomialCombination h u)| ≤ coefficientHeight u := by
    by_cases ht : t ∈ (monomialCombination h u).support
    · obtain ⟨J, _, hJ⟩ := (mem_support_monomialCombination_iff h u t).mp ht
      rw [coeff_monomialCombination h u J hJ]
      exact abs_le_coefficientHeight u J
    · rw [notMem_support_iff.mp ht, abs_zero]
      exact coefficientHeight_nonneg _
  have hs (σ : Equiv.Perm (Fin k)) (x : ℤ) : |(Equiv.Perm.sign σ : ℤ) • x| = |x| := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [alternantCombination_eq_sum]
  refine (abs_coeff_gridReduce_sum_monomial_mul hm Finset.univ
    (fun p : powersetCard (Fin m) k × Equiv.Perm (Fin k) => alternantExponent p.1 p.2) d
    (fun p _ i => (powersetCard.ofFinEmbEquiv.symm p.1 (p.2 i)).isLt)
    (fun p => (Equiv.Perm.sign p.2 : ℤ) • v p.1)
    (monomialCombination h u) (degreeOf_monomialCombination_le h u) hu).trans ?_
  simp only [hs, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  exact le_of_eq (by ring)

theorem BasisArithmetic.product_bound (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    (z w : R) :
    coefficientHeight (S.equivFun (z * w)) ≤
      (k.factorial : ℤ) * 3 ^ k * (∑ J, |S.equivFun z J|) * coefficientHeight (B.equivFun w) := by
  have := coefficientHeight_nonneg (B.equivFun w)
  apply coefficientHeight_le (by positivity)
  intro J
  change |S.repr (z * w) J| ≤ _
  rw [← H.read_product]
  exact product_coeff_bound hm h _ _ _

theorem BasisArithmetic.sum_bound (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    {ι : Type*} [Fintype ι] (z w : ι → R) :
    coefficientHeight (S.equivFun (∑ i, z i * w i)) ≤
      (k.factorial : ℤ) * 3 ^ k *
        ∑ i, (∑ J, |S.equivFun (z i) J|) * coefficientHeight (B.equivFun (w i)) := by
  have hn : ∀ i, 0 ≤ coefficientHeight (B.equivFun (w i)) := fun _ => coefficientHeight_nonneg _
  apply coefficientHeight_le
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hn i))
  intro J
  rw [map_sum, Finset.sum_apply, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_assoc]
  exact (abs_le_coefficientHeight _ J).trans (H.product_bound hm (z i) (w i))

/-- The witnesses come from the two actual integral bases, with both input norms one. -/
theorem BasisArithmetic.product_sharp (H : BasisArithmetic h B S)
    (hm : 2 ≤ m) (hk : 2 * k ^ 2 + k ≤ m) :
    ∃ z w : R, (∑ J, |S.equivFun z J|) = 1 ∧ coefficientHeight (B.equivFun w) = 1 ∧
      coefficientHeight (S.equivFun (z * w)) = (k.factorial : ℤ) * 3 ^ k := by
  obtain ⟨v, u, J, hv, hu, ⟨i, hi⟩, he⟩ := exists_sharp_product h hk
  have hu' : coefficientHeight u = 1 :=
    le_antisymm (coefficientHeight_le (by decide) hu) (hi ▸ abs_le_coefficientHeight u i)
  let z := S.equivFun.symm v
  let w := B.equivFun.symm u
  have hz : S.equivFun z = v := S.equivFun.apply_symm_apply _
  have hw : B.equivFun w = u := B.equivFun.apply_symm_apply _
  refine ⟨z, w, by rw [hz, hv], by rw [hw, hu'], le_antisymm ?_ ?_⟩
  · simpa only [hz, hw, hv, hu', mul_one] using H.product_bound hm z w
  · have ht : S.equivFun (z * w) J = (k.factorial : ℤ) * 3 ^ k := by
      change S.repr (z * w) J = _
      rw [← H.read_product, hz, hw, he]
    exact ht ▸ (le_abs_self _).trans (abs_le_coefficientHeight (S.equivFun (z * w)) J)

end RSF
