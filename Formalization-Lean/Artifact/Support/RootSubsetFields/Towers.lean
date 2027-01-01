import Artifact.Support.FieldTheory.Tower
import Artifact.Support.GroupTheory.SmallIndex
import Artifact.Support.RootSubsetFields.BaseChange
import Artifact.Support.RootSubsetFields.Embeddings

/-!
# Optimal step degrees for towers leading to a root-subset field

An upward step of degree smaller than the number of labels preserves the
alternating group in the base-change image. Descents enlarge this image.
For sharpness, adjoin the selected roots one at a time, starting from the
ground field and from the subset field. The two paths have the same endpoint.
-/

namespace RootSubsetFields

open IntermediateField RSFBase

variable {ι k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    {α : ι → K} (ρ : Gal(K/k) →* Equiv.Perm ι)
    (hact : ∀ (σ : Gal(K/k)) i, σ (α i) = α (ρ σ i))
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)
    (j : K →ₐ[k] E)

theorem baseGroup_antitone : Antitone (baseGroup ρ j) :=
  fun _ _ h => Subgroup.map_mono (fixingSubgroup_le ((gc_map_comap j).monotone_u h))

include hfull in
theorem baseGroup_bot : baseGroup ρ j ⊥ = ⊤ := by
  have hb : (⊥ : IntermediateField k E).comap j = ⊥ := by
    rw [← IntermediateField.map_bot j, comap_map]
  rw [baseGroup, hb, fixingSubgroup_bot, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.mpr hfull]

variable [FiniteDimensional k K] [IsGalois k K]

/-- With a faithful permutation action, the step degree factors as the index
of the new image times the degree of the corresponding step after adjoining K. -/
theorem baseGroup_relIndex_mul_relfinrank (hρ : Function.Injective ρ)
    {U V : IntermediateField k E} [FiniteDimensional k U] [FiniteDimensional k V] (h : U ≤ V) :
    (baseGroup ρ j V).relIndex (baseGroup ρ j U) *
      (U ⊔ j.fieldRange).relfinrank (V ⊔ j.fieldRange) = U.relfinrank V := by
  have card (F : IntermediateField k E) [FiniteDimensional k F] :
      Nat.card (F.comap j).fixingSubgroup = F.relfinrank (F ⊔ j.fieldRange) := by
    have he := compositumDegree_eq_relIndex_of_embedding j F ⊤
    rw [fixingSubgroup_top, Subgroup.relIndex_bot_left, ← AlgHom.fieldRange_eq_map] at he
    exact he.symm
  have index := Subgroup.relIndex_mul_relIndex ⊥ (V.comap j).fixingSubgroup
    (U.comap j).fixingSubgroup bot_le (fixingSubgroup_le ((gc_map_comap j).monotone_u h))
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at index
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (V.comap j).fixingSubgroup))
  rw [baseGroup, baseGroup, Subgroup.relIndex_map_map_of_injective _ _ hρ,
    ← mul_assoc, index, card U, relfinrank_mul_relfinrank le_sup_left (sup_le_sup_right h _),
    mul_comm (Nat.card _), card V, relfinrank_mul_relfinrank h le_sup_left]

/-- For nested base fields, the index of the smaller permutation image in
the larger one is bounded by the step degree. -/
theorem baseGroup_relIndex_le {U V : IntermediateField k E}
    [FiniteDimensional k U] [FiniteDimensional k V] (h : U ≤ V) :
    (baseGroup ρ j V).relIndex (baseGroup ρ j U) ≤ U.relfinrank V := by
  have hd : 0 < U.relfinrank V := by
    have hp := Module.finrank_pos (R := k) (M := V)
    rw [← finrank_bot_mul_relfinrank h] at hp
    exact Nat.pos_of_mul_pos_left hp
  have hle : U ⊔ (V.comap j).map j ≤ V := sup_le h (map_le_iff_le_comap.mpr le_rfl)
  calc
    _ ≤ (V.comap j).fixingSubgroup.relIndex (U.comap j).fixingSubgroup := by
      rw [baseGroup, baseGroup, ← Subgroup.relIndex_comap]
      apply Subgroup.relIndex_le_of_le_left (Subgroup.le_comap_map _ _)
      rw [Subgroup.relIndex, Subgroup.index_eq_card]
      exact Nat.card_pos.ne'
    _ = compositumDegree U ((V.comap j).map j) :=
      (compositumDegree_eq_relIndex_of_embedding j U _).symm
    _ ≤ _ := Nat.le_of_dvd hd (dvd_of_mul_right_eq _ (relfinrank_mul_relfinrank le_sup_left hle))

section SmallSteps

variable [Fintype ι] [DecidableEq ι] {d : ℕ} {F : IntermediateField k E}
    (hm : 5 ≤ Nat.card ι) (hd : d < Nat.card ι)

include hfull hm hd in
/-- Every finite tower of small steps, in either direction, retains the
alternating group in the image on the labels. -/
theorem alternatingGroup_le_baseGroup_of_tower (h : BidirectionalTower d ⊥ F) :
    alternatingGroup ι ≤ baseGroup ρ j F := by
  have hstep (U V : IntermediateField k E) (s : DegreeStep d U V) :
      alternatingGroup ι ≤ baseGroup ρ j U ↔ alternatingGroup ι ≤ baseGroup ρ j V := by
    have := s.finite_left
    have := s.2.1
    exact ⟨fun hA => alternatingGroup_le_of_relIndex_lt hm hA
      (lt_of_le_of_lt ((baseGroup_relIndex_le ρ j s.1).trans s.2.2) hd),
      fun hA => hA.trans (baseGroup_antitone ρ j s.1)⟩
  apply (h.iff_of_step (P := fun L => alternatingGroup ι ≤ baseGroup ρ j L) hstep).mp
  rw [baseGroup_bot ρ hfull j]
  exact le_top

include hact hinj hfull hm hd in
/-- A tower of steps smaller than the number of roots preserves the full
degree of every root-subset field after base change. -/
theorem baseChange_degree_of_tower (T : Finset ι) (h : BidirectionalTower d ⊥ F) :
    compositumDegree F ((subsetField k α T).map j) = (Nat.card ι).choose T.card := by
  have := h.finite_right
  exact baseChange_degree_of_alternating ρ hact hinj j F T (by omega)
    (alternatingGroup_le_baseGroup_of_tower ρ hfull j hm hd h)

end SmallSteps

section Adjoining

include hact hinj

/-- The subset field lies in the field generated by its selected roots. -/
theorem subsetField_le_adjoin_roots (T : Finset ι) :
    subsetField k α T ≤ adjoin k (α '' (T : Set ι)) := by
  classical
  rw [subsetField_eq_fixedField ρ hact hinj, ← IsGalois.fixedField_fixingSubgroup
    (adjoin k (α '' (T : Set ι)))]
  apply fixedField_le
  intro σ hσ
  rw [RSFBase.fixes_adjoin_iff] at hσ
  rw [mem_rootStabilizer_iff, Finset.map_eq_image]
  have hs : ∀ i ∈ T, (ρ σ).toEmbedding i = id i := by
    intro i hi
    exact hinj ((hact σ i).symm.trans (hσ _ ⟨i, hi, rfl⟩))
  rw [Finset.image_congr hs, Finset.image_id]

variable [Finite ι]

/-- Even after adjoining other elements of the ambient Galois extension,
the degree of one additional root is at most the number of labels. -/
theorem compositumDegree_adjoin_root_le (L : IntermediateField k K) (i : ι) :
    compositumDegree L (adjoin k {α i}) ≤ Nat.card ι := by
  have hfix : (adjoin k {α i}).fixingSubgroup =
      (MulAction.stabilizer (Equiv.Perm ι) i).comap ρ := by
    ext σ
    rw [RSFBase.fixes_adjoin_iff, Set.forall_mem_singleton, hact, hinj.eq_iff,
      Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
    rfl
  let H := L.fixingSubgroup.map ρ
  have hsub : (MulAction.stabilizer (Equiv.Perm ι) i).subgroupOf H =
      MulAction.stabilizer H i := by
    ext σ
    rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
      Subgroup.smul_def]
  rw [compositumDegree_eq_relIndex, hfix, Subgroup.relIndex_comap,
    Subgroup.relIndex, hsub, MulAction.index_stabilizer]
  exact Set.ncard_le_card _

/-- Adjoining the selected roots one by one gives an increasing tower,
starting at any intermediate field. -/
theorem increasingTower_adjoin_roots (L : IntermediateField k K) (T : Finset ι) :
    IncreasingTower (Nat.card ι) L (L ⊔ adjoin k (α '' (T : Set ι))) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, adjoin_empty, sup_bot_eq]
  | @insert i T _ ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Set.union_comm,
      adjoin_union, ← sup_assoc]
    exact ih.tail ⟨le_sup_left, inferInstance, compositumDegree_adjoin_root_le ρ hact hinj _ _⟩

/-- Starting either at the ground field or at the subset field, adjoining
the same selected roots gives two increasing towers with a common endpoint. -/
theorem exists_increasingTowers_to_common_field (T : Finset ι) :
    ∃ L : IntermediateField k E, (subsetField k α T).map j ≤ L ∧
      IncreasingTower (Nat.card ι) ⊥ L ∧
      IncreasingTower (Nat.card ι) ((subsetField k α T).map j) L := by
  let L := adjoin k (α '' (T : Set ι))
  have hle := subsetField_le_adjoin_roots ρ hact hinj T
  have h₁ := increasingTower_adjoin_roots ρ hact hinj ⊥ T
  have h₂ := increasingTower_adjoin_roots ρ hact hinj (subsetField k α T) T
  rw [bot_sup_eq] at h₁
  rw [sup_eq_right.mpr hle] at h₂
  refine ⟨L.map j, map_mono j hle, ?_, h₂.map j⟩
  simpa only [IntermediateField.map_bot] using h₁.map j

end Adjoining

section Minima

variable [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (hpos : 0 < T.card) (hsmall : 2 * T.card < Nat.card ι)
    (hm : 5 ≤ Nat.card ι)

include hact hinj hfull hpos hsmall

omit [DecidableEq ι] in
/-- The direct extension is optimal among increasing towers ending at the
specified subset field. -/
theorem isLeast_increasingTower_subsetField :
    IsLeast {d | IncreasingTower d ⊥ ((subsetField k α T).map j)}
      ((Nat.card ι).choose T.card) := by
  have hat := isAtom_map_of_isAtom j (subsetField_isAtom ρ hact hinj hfull T hpos hsmall)
  have := ((subsetField k α T).equivMap j).toLinearEquiv.finiteDimensional
  rw [← subsetField_degree ρ hact hinj hfull T,
    ((subsetField k α T).equivMap j).toLinearEquiv.finrank_eq]
  exact isLeast_increasingTower_of_isAtom hat

include hm

/-- Any tower reaching a field containing the chosen subset field needs a
step at least as large as the number of labels. -/
theorem card_le_of_tower_to_overfield {d : ℕ} {F : IntermediateField k E}
    (hle : (subsetField k α T).map j ≤ F) (h : BidirectionalTower d ⊥ F) :
    Nat.card ι ≤ d := by
  by_contra! hd
  have heq := baseChange_degree_of_tower ρ hact hinj hfull j hm hd T h
  rw [compositumDegree, sup_eq_left.mpr hle, relfinrank_self,
    ← subsetField_degree ρ hact hinj hfull T] at heq
  exact (subsetField_isAtom ρ hact hinj hfull T hpos hsmall).ne_bot
    (finrank_eq_one_iff.mp heq.symm)

/-- When the final field only needs to contain the subset field, the optimal
bound for increasing towers is the number of labels. -/
theorem isLeast_increasingTower_to_overfield :
    IsLeast {d | ∃ F : IntermediateField k E, (subsetField k α T).map j ≤ F ∧
      IncreasingTower d ⊥ F} (Nat.card ι) := by
  obtain ⟨L, hle, hup, _⟩ := exists_increasingTowers_to_common_field ρ hact hinj j T
  refine ⟨⟨L, hle, hup⟩, ?_⟩
  rintro d ⟨F, hf, h⟩
  exact card_le_of_tower_to_overfield ρ hact hinj hfull j T hpos hsmall hm hf h.bidirectional

/-- Allowing descents gives the same sharp bound while requiring the final
field to equal the specified subset field. -/
theorem isLeast_bidirectionalTower_subsetField :
    IsLeast {d | BidirectionalTower d ⊥ ((subsetField k α T).map j)} (Nat.card ι) := by
  obtain ⟨L, _, hup, hdown⟩ := exists_increasingTowers_to_common_field ρ hact hinj j T
  refine ⟨Relation.EqvGen.trans _ L _ hup.bidirectional
    (Relation.EqvGen.symm _ _ hdown.bidirectional), ?_⟩
  intro d h
  exact card_le_of_tower_to_overfield ρ hact hinj hfull j T hpos hsmall hm le_rfl h

end Minima

end RootSubsetFields
