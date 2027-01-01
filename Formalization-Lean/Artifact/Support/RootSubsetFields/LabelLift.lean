import Artifact.Support.RootSubsetFields.FiberCount

/-! # Lifting a field endomorphism to root labels at simple ramification

A split product with at most one repeated pair of labels admits a permutation
lifting any endomorphism preserving the product. The lift fixes both copies
of a double root and preserves every subset whose product is fixed.
-/

namespace RootSubsetFields
open Polynomial

variable {ι L : Type*} [Field L] {α : ι → L} {φ : L →+* L} {σ : Equiv.Perm ι}

/-- The selected roots, counted with multiplicity, are transported by a lift. -/
theorem map_subsetPoly_of_lift (hσ : ∀ i, φ (α i) = α (σ i)) (T : Finset ι) :
    (subsetPoly α T).map φ = subsetPoly α (T.map σ.toEmbedding) := by
  simp only [subsetPoly, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    Finset.prod_map, hσ, Equiv.coe_toEmbedding]

variable [Fintype ι]

/-- Every label has its value among the roots of the full product. -/
theorem isRoot_subsetPoly_univ (α : ι → L) (i : ι) :
    (subsetPoly α Finset.univ).IsRoot (α i) := by
  apply (mem_roots (monic_prod_X_sub_C α Finset.univ).ne_zero).mp
  change α i ∈ (subsetPoly α Finset.univ).roots
  rw [roots_subsetPoly]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- An endomorphism preserving the full product lifts to a permutation of the
labels. Every label of a fixed value is individually fixed. -/
theorem exists_subsetPoly_label_lift (hα : Nat.card ι ≤ (Set.range α).ncard + 1)
    (hf : (subsetPoly α Finset.univ).map φ = subsetPoly α Finset.univ) :
    ∃ σ : Equiv.Perm ι, (∀ i, φ (α i) = α (σ i)) ∧
      (∀ i, φ (α i) = α i → σ i = i) ∧ (∀ i j, i ≠ j → α i = α j → σ i = i) := by
  classical
  have hm : ∀ i, ∃ j, φ (α i) = α j ∧ (φ (α i) = α i → j = i) := by
    intro i
    by_cases hi : φ (α i) = α i
    · exact ⟨i, hi, fun _ => rfl⟩
    have hr := (isRoot_subsetPoly_univ α i).map (f := φ)
    rw [hf] at hr
    have he : φ (α i) ∈ (subsetPoly α Finset.univ).roots :=
      (mem_roots (monic_prod_X_sub_C α Finset.univ).ne_zero).mpr hr
    rw [roots_subsetPoly] at he
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp he
    exact ⟨j, hj.symm, fun h => (hi h).elim⟩
  choose τ hτ hfix using hm
  have hd : ∀ i j, i ≠ j → α i = α j → τ i = i := by
    intro i j hij he
    apply hfix i
    obtain ⟨hr, hu⟩ := subsetPoly_unique_double_root hα hij he
    apply hu
    have h := eq_rootMultiplicity_map (p := subsetPoly α Finset.univ) φ.injective (α i)
    rw [hf, hr] at h
    exact h.le
  have hi : Function.Injective τ := by
    intro i j he
    by_contra hn
    have hav : α i = α j := φ.injective (by rw [hτ, hτ, he])
    exact hn ((hd i j hn hav).symm.trans (he.trans (hd j i (Ne.symm hn) hav.symm)))
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hi), hτ, hfix, hd⟩

/-- Fixing both copies of the only possible double root prevents an
invariant product from exchanging the two labels. -/
theorem map_subsetPoly_eq_self_iff_label_stable (hα : Nat.card ι ≤ (Set.range α).ncard + 1)
    (hσ : ∀ i, φ (α i) = α (σ i)) (hd : ∀ i j, i ≠ j → α i = α j → σ i = i)
    {k : ℕ} (T : Set.powersetCard ι k) :
    (subsetPoly α T.val).map φ = subsetPoly α T.val ↔ T.val.map σ.toEmbedding = T.val := by
  rw [map_subsetPoly_of_lift hσ]
  refine ⟨fun he => ?_, fun h => congrArg (subsetPoly α) h⟩
  let U : Set.powersetCard ι k := ⟨T.val.map σ.toEmbedding, (Finset.card_map _).trans T.prop⟩
  by_contra hne
  have hTU : T ≠ U := fun h => hne (congrArg Subtype.val h.symm)
  obtain ⟨i, j, hi, hi', _, _, hij, hval⟩ := subsetPoly_exchange hα he.symm hTU
  exact hi' (Finset.mem_map.mpr ⟨i, hi, hd i j hij hval⟩)

omit [Field L]

/-- Fixed labels outnumber the distinct fixed values by at most one. -/
theorem ncard_fixed_labels_le (hα : Nat.card ι ≤ (Set.range α).ncard + 1)
    (σ : Equiv.Perm ι) :
    {i | σ i = i}.ncard ≤ (α '' {i | σ i = i}).ncard + 1 := by
  apply (Set.ncard_le_ncard_image_add_one_iff _ α).mpr
  intro i _ j _ u _ v _ he he' hij huv
  exact unique_label_collision hα hij huv he he'

/-- Every moving label has a distinct value, different from the value of
any fixed label. This gives both the two-cycle and the three-cycle bounds. -/
theorem ncard_moving_labels_le (hd : ∀ i j, i ≠ j → α i = α j → σ i = i) (r : ℕ) :
    {i | (σ ^ r) i = i ∧ σ i ≠ i}.ncard ≤
      (α '' {i | (σ ^ r) i = i}).ncard - (α '' {i | σ i = i}).ncard := by
  have hsub : α '' {i | σ i = i} ⊆ α '' {i | (σ ^ r) i = i} := by
    apply Set.image_mono
    intro i hi
    exact Function.IsFixedPt.perm_pow (show Function.IsFixedPt σ i from hi) r
  rw [← Set.ncard_sdiff hsub ((Set.toFinite _).image α)]
  refine Set.ncard_le_ncard_of_injOn α ?_ ?_ (((Set.toFinite _).image α).sdiff)
  · rintro i ⟨hi, hn⟩
    refine ⟨⟨i, hi, rfl⟩, ?_⟩
    rintro ⟨j, hj, he⟩
    exact hn (hd i j (fun h => hn (h.symm ▸ (show σ j = j from hj))) he.symm)
  · intro i hi j _ he
    exact by_contra fun hn => hi.2 (hd i j hn he)

end RootSubsetFields

namespace RootSubsetFields

variable {ι L : Type*} [Field L] {α : ι → L}

/-- The action of repeated label permutations on the roots. -/
theorem label_perm_pow {σ : Equiv.Perm ι} {p s : ℕ}
    (hσ : ∀ i, α (σ i) = (α i) ^ (p ^ s)) (j : ℕ) (i : ι) :
    α ((σ ^ j) i) = (α i) ^ (p ^ (s * j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' σ, Equiv.Perm.mul_apply, hσ, ih, ← pow_mul, Nat.mul_succ, pow_add]

end RootSubsetFields
