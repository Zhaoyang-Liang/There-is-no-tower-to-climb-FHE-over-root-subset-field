import Artifact.Support.RootSubsetFields.Fields
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Set.PowersetCard

/-! # Triples stable under the third Frobenius in degree 74 -/

namespace RSF
open RootSubsetFields Polynomial

variable {F : Type*} [Field F] {x : F}

private theorem pow_seventyThree_of_pow74 (h : x ^ 74 = x) (hx : x ≠ 0) : x ^ 73 = 1 := by
  apply mul_right_cancel₀ hx
  rw [← pow_succ, h, one_mul]

/-- Among the roots of X^74 - X only zero and one are fixed by the eighth power. -/
theorem pow_eight_eq_self_iff_of_pow74 (h : x ^ 74 = x) :
    x ^ 8 = x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h8
    by_cases hx : x = 0
    · exact Or.inl hx
    have h7 : x ^ 7 = 1 := by
      apply mul_right_cancel₀ hx
      rw [← pow_succ, h8, one_mul]
    have hg := pow_gcd_eq_one.mpr ⟨pow_seventyThree_of_pow74 h hx, h7⟩
    rw [show Nat.gcd 73 7 = 1 by decide, pow_one] at hg
    exact Or.inr hg
  · rintro (rfl | rfl) <;> simp

/-- Three applications of the eighth power fix every root since 512 = 7·73 + 1. -/
theorem pow_eight_thrice_of_pow74 (h : x ^ 74 = x) : ((x ^ 8) ^ 8) ^ 8 = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← pow_mul, ← pow_mul, show 8 * 8 * 8 = 73 * 7 + 1 by decide, pow_succ,
    pow_mul, pow_seventyThree_of_pow74 h hx, one_pow, one_mul]

variable {ι : Type*} [Fintype ι] [CharP F 2] (v : ι → F)
    (hprod : (∏ i, (X - C (v i))) = X ^ 74 - X)

include hprod in
omit [CharP F 2] in
private theorem pow74_iff_mem_range (y : F) : y ^ 74 = y ↔ ∃ i, v i = y := by
  have he := congrArg (Polynomial.eval y) hprod
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_pow] at he
  rw [← sub_eq_zero, ← he, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

include hprod in
/-- Every nontrivial root belongs to a three-element subset whose polynomial
is fixed by the third Frobenius. -/
theorem exists_stable_triple_of_pow74 (i : ι) (hi : ¬ (v i = 0 ∨ v i = 1)) :
    ∃ U : Set.powersetCard ι 3, i ∈ U.val ∧
      (subsetPoly v U.val).map (iterateFrobenius F 2 3) = subsetPoly v U.val := by
  classical
  let σ := iterateFrobenius F 2 3
  have h74 := (pow74_iff_mem_range v hprod (v i)).mpr ⟨i, rfl⟩
  have hne : σ (v i) ≠ v i := mt (pow_eight_eq_self_iff_of_pow74 h74).mp hi
  have hcyc : σ (σ (σ (v i))) = v i := pow_eight_thrice_of_pow74 h74
  have step (y : F) (hy : y ^ 74 = y) : (σ y) ^ 74 = σ y := by
    rw [← map_pow, hy]
  obtain ⟨j, hj⟩ := (pow74_iff_mem_range v hprod _).mp (step _ h74)
  obtain ⟨k, hk⟩ := (pow74_iff_mem_range v hprod _).mp (step _ (step _ h74))
  have hij : i ≠ j := fun h => hne (hj.symm.trans (congrArg v h.symm))
  have hjk : j ≠ k := by
    intro h
    exact hne (σ.injective (hk.symm.trans ((congrArg v h.symm).trans hj)))
  have hik : i ≠ k := by
    intro h
    have hh : σ (σ (v i)) = v i := hk.symm.trans (congrArg v h.symm)
    exact hne ((congrArg σ hh).symm.trans hcyc)
  have hmem : i ∉ ({j, k} : Finset ι) := by simp [hij, hik]
  have hc : ({i, j, k} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem hmem, Finset.card_pair hjk]
  refine ⟨⟨{i, j, k}, hc⟩, Finset.mem_insert_self _ _, ?_⟩
  change (subsetPoly v {i, j, k}).map σ = subsetPoly v {i, j, k}
  rw [subsetPoly, Finset.prod_insert hmem,
    Finset.prod_insert (by simpa using hjk), Finset.prod_singleton]
  simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, hj, hk, hcyc]
  ac_rfl

include hprod in
/-- With 74 distinct labelled roots the 72 nontrivial labels require at
least 24 stable triples. This count does not require enumerating any subsets. -/
theorem stable_triples_pow74_lower (hv : Function.Injective v) (hc : Nat.card ι = 74) :
    24 ≤ Nat.card {U : Set.powersetCard ι 3 //
      (subsetPoly v U.val).map (iterateFrobenius F 2 3) = subsetPoly v U.val} := by
  classical
  let S := {U : Set.powersetCard ι 3 //
    (subsetPoly v U.val).map (iterateFrobenius F 2 3) = subsetPoly v U.val}
  let B := Finset.univ.filter fun i => v i = 0 ∨ v i = 1
  have hB : B.card ≤ 2 := by
    rw [← Finset.card_pair (show (0 : F) ≠ 1 from zero_ne_one)]
    apply Finset.card_le_card_of_injOn v _ hv.injOn
    intro i hi
    simpa using (Finset.mem_filter.mp hi).2
  let D := Finset.univ.biUnion (fun U : S => U.val.val)
  have hD : D.card ≤ Nat.card S * 3 := by
    have h3 (U : S) : U.val.val.card = 3 := U.val.property
    refine Finset.card_biUnion_le.trans ?_
    simp only [h3, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    exact le_rfl
  have hcover : Finset.univ ⊆ B ∪ D := by
    intro i _
    by_cases hi : v i = 0 ∨ v i = 1
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    obtain ⟨U, hiU, hU⟩ := exists_stable_triple_of_pow74 v hprod i hi
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨⟨U, hU⟩, Finset.mem_univ _, hiU⟩))
  have hl := (Finset.card_le_card hcover).trans (Finset.card_union_le B D)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hc] at hl
  change 24 ≤ Nat.card S
  omega

end RSF
