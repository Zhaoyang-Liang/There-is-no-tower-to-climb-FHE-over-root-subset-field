import Artifact.Support.RootSubsetFields.Reduction
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.Roots

/-! # Fibers of the labelled subset-polynomial map

If the labelling loses at most one value, an equality between two distinct
subset products can arise only by exchanging the two labels of a double root.
-/

namespace RootSubsetFields

open Polynomial Set

variable {ι L : Type*} [Field L] {α : ι → L} {k : ℕ}

/-- With distinct labels, every subset polynomial identifies its subset. -/
theorem subsetPoly_powersetCard_injective (hα : Function.Injective α) (k : ℕ) :
    Function.Injective (fun T : powersetCard ι k => subsetPoly α T.val) :=
  (subsetPoly_injective hα).comp Subtype.val_injective

/-- A labelled product has one root for each label, including repetitions. -/
theorem roots_subsetPoly (α : ι → L) (T : Finset ι) :
    (subsetPoly α T).roots = T.val.map α := by
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod, subsetPoly] using
    roots_multiset_prod_X_sub_C (T.val.map α)

theorem rootMultiplicity_subsetPoly [DecidableEq L] (α : ι → L) (T : Finset ι) (x : L) :
    rootMultiplicity x (subsetPoly α T) = (T.filter fun i => x = α i).card := by
  rw [← count_roots, roots_subsetPoly, Multiset.count_map, ← Finset.filter_val, Finset.card_val]

variable [Finite ι] (hα : Nat.card ι ≤ (Set.range α).ncard + 1)
include hα

omit [Field L] in
/-- Any two pairs of distinct labels with coincident images are the same
unordered pair. -/
theorem unique_label_collision {i j u v : ι} (hij : i ≠ j) (huv : u ≠ v)
    (he : α i = α j) (he' : α u = α v) : ({i, j} : Set ι) = {u, v} := by
  have h : (Set.univ : Set ι).ncard ≤ (α '' Set.univ).ncard + 1 := by
    simpa only [ncard_univ, image_univ] using hα
  exact (Set.ncard_le_ncard_image_add_one_iff Set.univ α).mp h
    i (mem_univ _) j (mem_univ _) u (mem_univ _) v (mem_univ _) he he' hij huv

omit hα [Finite ι] in
private theorem exists_matching_label {T U : Finset ι} (he : subsetPoly α T = subsetPoly α U)
    {i : ι} (hi : i ∈ T) : ∃ j ∈ U, α i = α j := by
  have h : α i ∈ (subsetPoly α U).roots := by
    rw [← he, roots_subsetPoly]
    exact Multiset.mem_map.mpr ⟨i, hi, rfl⟩
  rw [roots_subsetPoly] at h
  obtain ⟨j, hj, hj'⟩ := Multiset.mem_map.mp h
  exact ⟨j, hj, hj'.symm⟩

/-- Distinct subsets in a common fiber exchange two labels of the same root. -/
theorem subsetPoly_exchange {T U : powersetCard ι k}
    (he : subsetPoly α T.val = subsetPoly α U.val) (hne : T ≠ U) :
    ∃ i j, i ∈ T.val ∧ i ∉ U.val ∧ j ∈ U.val ∧ j ∉ T.val ∧ i ≠ j ∧ α i = α j := by
  obtain ⟨i, hi, hi'⟩ := (powersetCard.exists_mem_notMem_iff_ne T U).mp hne
  obtain ⟨j, hj, hj'⟩ := (powersetCard.exists_mem_notMem_iff_ne U T).mp hne.symm
  obtain ⟨u, hu, hu'⟩ := exists_matching_label he hi
  obtain ⟨v, hv, hv'⟩ := exists_matching_label he.symm hj
  have hiu : i ≠ u := fun h => hi' (h.symm ▸ hu)
  have hjv : j ≠ v := fun h => hj' (h.symm ▸ hv)
  have hij : i ≠ j := fun h => hi' (h.symm ▸ hj)
  have huj : j ∈ ({i, u} : Set ι) := by
    rw [unique_label_collision hα hiu hjv hu' hv']
    exact mem_insert _ _
  have hju : j = u := (mem_insert_iff.mp huj).resolve_left hij.symm
  exact ⟨i, j, hi, hi', hj, hj', hij, hju.symm ▸ hu'⟩

/-- In a fiber, membership of one of the two colliding labels determines
every other membership. -/
theorem subsetPoly_eq_of_collision_flag {i j : ι} (hij : i ≠ j) (ha : α i = α j)
    {T U : powersetCard ι k} (he : subsetPoly α T.val = subsetPoly α U.val)
    (hflag : i ∈ T.val ↔ i ∈ U.val) : T = U := by
  by_contra hne
  obtain ⟨u, v, hu, hu', hv, hv', huv, ha'⟩ := subsetPoly_exchange hα he hne
  have h : i ∈ ({u, v} : Set ι) := by
    rw [← unique_label_collision hα hij huv ha ha']
    exact mem_insert _ _
  rcases mem_insert_iff.mp h with rfl | heq
  · exact hu' (hflag.mp hu)
  · have : i = v := heq
    subst v
    exact hv' (hflag.mpr hv)

/-- Every fiber has cardinality at most two, regardless of the degree
or monicity of the target polynomial. -/
theorem subsetPoly_fiber_ncard_le_two (k : ℕ) (g : L[X]) :
    {T : powersetCard ι k | subsetPoly α T.val = g}.ncard ≤ 2 := by
  let s := {T : powersetCard ι k | subsetPoly α T.val = g}
  by_cases hs : 1 < s.ncard
  · obtain ⟨T, hT, U, hU, hne⟩ := (Set.one_lt_ncard (s := s)).mp hs
    change subsetPoly α T.val = g at hT
    change subsetPoly α U.val = g at hU
    obtain ⟨i, j, hi, hi', _, _, hij, ha⟩ := subsetPoly_exchange hα (hT.trans hU.symm) hne
    have hsub : s ⊆ {T, U} := by
      intro V hV
      change subsetPoly α V.val = g at hV
      by_cases hv : i ∈ V.val
      · exact Or.inl (subsetPoly_eq_of_collision_flag hα hij ha (hV.trans hT.symm)
          (iff_of_true hv hi))
      · exact Or.inr (subsetPoly_eq_of_collision_flag hα hij ha (hV.trans hU.symm)
          (iff_of_false hv hi'))
    exact (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_pair hne)
  · exact (le_of_not_gt hs).trans (by decide)


omit [Field L] in
/-- For a coincident pair, no third label has the same image. -/
theorem label_eq_iff_of_collision {i j : ι} (hij : i ≠ j) (ha : α i = α j) (u : ι) :
    α i = α u ↔ u = i ∨ u = j := by
  constructor
  · intro he
    by_cases hu : i = u
    · exact Or.inl hu.symm
    have h : u ∈ ({i, j} : Set ι) := by
      rw [unique_label_collision hα hij hu ha he]
      exact mem_insert_of_mem _ (mem_singleton _)
    exact h
  · rintro (rfl | rfl)
    · rfl
    · exact ha

/-- A subset containing exactly one label of the coincident pair has a
simple root at their common value. -/
theorem rootMultiplicity_subsetPoly_one_of_collision {i j : ι} (hij : i ≠ j) (ha : α i = α j)
    {T : Finset ι} (hi : i ∈ T) (hj : j ∉ T) :
    rootMultiplicity (α i) (subsetPoly α T) = 1 := by
  classical
  have he : (T.filter fun u => α i = α u) = {i} := by
    ext u
    rw [Finset.mem_filter, label_eq_iff_of_collision hα hij ha u, Finset.mem_singleton]
    refine ⟨?_, fun h => ⟨h.symm ▸ hi, Or.inl h⟩⟩
    rintro ⟨hu, rfl | rfl⟩
    · rfl
    · exact (hj hu).elim
  rw [rootMultiplicity_subsetPoly, he, Finset.card_singleton]

omit hα [Finite ι] in
/-- In the absence of collisions, even a single repeated fiber is impossible. -/
theorem subsetPoly_fiber_ncard_le_one [Finite ι] (hinj : Function.Injective α) (k : ℕ) (g : L[X]) :
    {T : powersetCard ι k | subsetPoly α T.val = g}.ncard ≤ 1 := by
  apply (Set.ncard_le_one (Set.toFinite _)).mpr
  intro T hT U hU
  exact subsetPoly_powersetCard_injective hinj k
    ((show subsetPoly α T.val = g from hT).trans (show subsetPoly α U.val = g from hU).symm)

omit hα [Finite ι] in
/-- Any label collision produces the unique double root of the full product. -/
theorem subsetPoly_unique_double_root [Fintype ι]
    (hα : Nat.card ι ≤ (Set.range α).ncard + 1)
    {i j : ι} (hij : i ≠ j) (ha : α i = α j) :
    rootMultiplicity (α i) (subsetPoly α Finset.univ) = 2 ∧
      ∀ y, 2 ≤ rootMultiplicity y (subsetPoly α Finset.univ) → y = α i := by
  classical
  constructor
  · have he : (Finset.univ.filter fun u => α i = α u) = {i, j} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, label_eq_iff_of_collision hα hij ha u]
    rw [rootMultiplicity_subsetPoly, he, Finset.card_pair hij]
  · intro y hy
    rw [rootMultiplicity_subsetPoly] at hy
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hy
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hmem : i ∈ ({u, v} : Set ι) := by
      rw [← unique_label_collision hα hij huv ha (hu'.symm.trans hv')]
      exact mem_insert _ _
    rcases mem_insert_iff.mp hmem with rfl | hi
    · exact hu'
    · exact hv'.trans (congrArg α (show i = v from hi)).symm

omit hα [Finite ι] in
/-- Two distinct subsets giving g force the unique double root of the
full product to occur in g with multiplicity exactly one. -/
theorem subsetPoly_fiber_double_root [Fintype ι]
    (hα : Nat.card ι ≤ (Set.range α).ncard + 1) {g : L[X]}
    (hd : 2 ≤ {T : powersetCard ι k | subsetPoly α T.val = g}.ncard) :
    ∃ x : L, rootMultiplicity x (subsetPoly α Finset.univ) = 2 ∧
      (∀ y, 2 ≤ rootMultiplicity y (subsetPoly α Finset.univ) → y = x) ∧
      rootMultiplicity x g = 1 ∧ X - C x ∣ g ∧ ¬ (X - C x) ^ 2 ∣ g := by
  obtain ⟨T, hT, U, hU, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hd
  change subsetPoly α T.val = g at hT
  change subsetPoly α U.val = g at hU
  obtain ⟨i, j, hi, _, _, hj, hij, ha⟩ := subsetPoly_exchange hα (hT.trans hU.symm) hne
  obtain ⟨h2, hu⟩ := subsetPoly_unique_double_root hα hij ha
  have h1 : rootMultiplicity (α i) g = 1 :=
    hT ▸ rootMultiplicity_subsetPoly_one_of_collision hα hij ha hi hj
  have hg : g ≠ 0 := hT ▸ (subsetPoly_monic α T.val).ne_zero
  refine ⟨α i, h2, hu, h1, ?_, ?_⟩
  · simpa [h1] using pow_rootMultiplicity_dvd g (α i)
  · simpa [h1] using pow_rootMultiplicity_not_dvd hg (α i)

end RootSubsetFields
