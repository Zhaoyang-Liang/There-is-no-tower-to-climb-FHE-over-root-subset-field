import Artifact.Article.Encoding.SlotCapacity
import Artifact.Article.Encoding.SlotTolerances

/-! # Infinite places in the lexicographic slot numbering

Every conjugation orbit is represented, including singleton orbits.
The place multiplicity is the weight in the tolerance product and in
the sum over inactive slots.
-/

noncomputable section
namespace RSF

open RSFBase RootSubsetFields NumberField Set
open scoped Classical ComplexConjugate

section Equivalence

variable {ι K : Type*} {m k : ℕ} [Field K] [CharZero K]
    (g : Fin m ≃ ι) (c : Equiv.Perm ι) (hinv : Function.Involutive c)
    (e : powersetCard ι k ≃ (K →ₐ[ℚ] ℂ))
    (hec : ∀ U, (starRingEnd ℂ).toRatAlgHom.comp (e U) = e (subsetConjugation k c U))

/-- Real slots have weight one, complex conjugate pairs have weight two. -/
def slotWeight (U : powersetCard ι k) : ℕ :=
  if subsetConjugation k c U = U then 1 else 2

theorem slotWeight_fixed {U : powersetCard ι k} (hu : subsetConjugation k c U = U) :
    slotWeight c U = 1 := by simp [slotWeight, hu]

theorem slotWeight_nonfixed {U : powersetCard ι k} (hu : subsetConjugation k c U ≠ U) :
    slotWeight c U = 2 := by simp [slotWeight, hu]

include hec in
theorem place_eq_iff_slot_or_conjugate (U V : powersetCard ι k) :
    InfinitePlace.mk (e U).toRingHom = InfinitePlace.mk (e V).toRingHom ↔
      U = V ∨ subsetConjugation k c U = V := by
  rw [InfinitePlace.mk_eq_iff]
  change (e U).toRingHom = (e V).toRingHom ∨
    ((starRingEnd ℂ).toRatAlgHom.comp (e U)).toRingHom = (e V).toRingHom ↔ _
  rw [hec]
  have aux (X Y : powersetCard ι k) :
      (e X).toRingHom = (e Y).toRingHom ↔ X = Y :=
    ⟨fun h => e.injective (AlgHom.ext fun x => RingHom.congr_fun h x), by rintro rfl; rfl⟩
  rw [aux, aux]

include hinv hec in
/-- The lexicographically first member of each orbit indexes one place. -/
def slotPlaceEquiv : slotReps g c k ≃ InfinitePlace K :=
  Equiv.ofBijective (fun U => InfinitePlace.mk (e U.val).toRingHom) (by
    constructor
    · intro U V h
      apply Subtype.ext
      rcases (place_eq_iff_slot_or_conjugate c e hec U.val V.val).mp h with h | h
      · exact h
      · have hu : subsetConjugation k c U.val ∈ slotReps g c k := h.symm ▸ V.property
        exact (slotReps_unique g c hinv U.val U.property hu).symm.trans h
    · intro w
      let U := e.symm w.embedding.toRatAlgHom
      have hw : InfinitePlace.mk (e U).toRingHom = w := by
        dsimp only [U]
        rw [e.apply_symm_apply]
        exact InfinitePlace.mk_embedding w
      rcases slotReps_cover g c hinv U with h | h
      · exact ⟨⟨U, h⟩, hw⟩
      · exact ⟨⟨_, h⟩,
          ((place_eq_iff_slot_or_conjugate c e hec U _).mpr (Or.inr rfl)).symm.trans hw⟩)

@[simp] theorem slotPlaceEquiv_apply (U : slotReps g c k) :
    slotPlaceEquiv g c hinv e hec U = InfinitePlace.mk (e U.val).toRingHom := rfl

theorem slotPlaceEquiv_real_iff (U : slotReps g c k) :
    (slotPlaceEquiv g c hinv e hec U).IsReal ↔ subsetConjugation k c U.val = U.val := by
  rw [slotPlaceEquiv_apply, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  change ((starRingEnd ℂ).toRatAlgHom.comp (e U.val)).toRingHom = (e U.val).toRingHom ↔ _
  rw [hec]
  exact ⟨fun h => e.injective (AlgHom.ext fun x => RingHom.congr_fun h x),
    fun h => congrArg (fun V => (e V).toRingHom) h⟩

theorem slotPlaceEquiv_mult (U : slotReps g c k) :
    (slotPlaceEquiv g c hinv e hec U).mult = slotWeight c U.val := by
  simp only [InfinitePlace.mult, slotWeight, slotPlaceEquiv_real_iff]

end Equivalence

section Reindex

variable {ι K : Type*} {m k : ℕ} [Field K] [NumberField K]
    {g : Fin m ≃ ι} {c : Equiv.Perm ι} [Fintype (slotReps g c k)]
    (p : slotReps g c k ≃ InfinitePlace K)
    (hp : ∀ U, (p U).mult = slotWeight c U.val)

include hp

/-- Transport the geometric mean from places to the supplied subset tolerances. -/
theorem slotPlace_tolerance_product (N : ℕ) (ε : slotReps g c k → ℝ) :
    (∏ w : InfinitePlace K, ε (p.symm w) ^ ((w.mult : ℝ) / N)) =
      ∏ U : slotReps g c k, ε U ^ ((slotWeight c U.val : ℝ) / N) := by
  rw [← Equiv.prod_comp p (fun w => ε (p.symm w) ^ ((w.mult : ℝ) / N))]
  simp only [Equiv.symm_apply_apply, hp]

variable [DecidableEq (slotReps g c k)]

/-- The weight of the complementary places is the sum over inactive slots. -/
theorem slotPlace_inactive_weight (D : Finset (slotReps g c k)) :
    (∑ w ∈ (D.map p.toEmbedding)ᶜ, w.mult) = ∑ U ∈ Dᶜ, slotWeight c U.val := by
  have h : (D.map p.toEmbedding)ᶜ = Dᶜ.map p.toEmbedding := by
    ext w
    obtain ⟨U, rfl⟩ := p.surjective w
    simp only [Finset.mem_compl, ← Equiv.coe_toEmbedding, Finset.mem_map']
  rw [h, Finset.sum_map]
  exact Finset.sum_congr rfl (fun U _ => hp U)

theorem slotPlace_inactive_card (D : Finset (slotReps g c k)) :
    (activeEmbeddings (D.map p.toEmbedding))ᶜ.card = ∑ U ∈ Dᶜ, slotWeight c U.val :=
  (inactiveEmbeddings_card _).trans (slotPlace_inactive_weight p hp D)

end Reindex

/-- The actual root and embedding labels, with the two numerical quantities
used in L9 written in both the place and lexicographic slot conventions. -/
theorem trinomial_slot_places {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let f := trinomial m
    let K := rootField f T
    let _ : NumberField K := NumberField.mk
    let N := m.choose T.card
    ∃ (g : Fin m ≃ Roots f) (c : Equiv.Perm (Roots f))
        (e : powersetCard (Roots f) T.card ≃ (K →ₐ[ℚ] ℂ))
        (p : slotReps g c T.card ≃ InfinitePlace K),
      (∀ i, sectorCenter m (j (root f (g i))) = indexedCenter i ∧ c (g i) = g i.rev) ∧
      (∀ U n, e U (subsetESymmIn ℚ (root f) T n) = j (subsetESymm (root f) U.val n)) ∧
      (∀ U, p U = InfinitePlace.mk (e U.val).toRingHom) ∧
      (∀ U, (p U).IsReal ↔ subsetConjugation T.card c U.val = U.val) ∧
      (∀ U, (p U).mult = slotWeight c U.val) ∧
      (∀ ε : slotReps g c T.card → ℝ,
        (∏ w : InfinitePlace K, ε (p.symm w) ^ ((w.mult : ℝ) / N)) =
          ∏ U, ε U ^ ((slotWeight c U.val : ℝ) / N)) ∧
      (∀ D : Finset (slotReps g c T.card),
        (∑ w ∈ (D.map p.toEmbedding)ᶜ, w.mult) = ∑ U ∈ Dᶜ, slotWeight c U.val) := by
  intro f K inst N
  obtain ⟨g, hg⟩ := splittingFieldLabels hm hev j
  obtain ⟨_, _, e, he⟩ := embeddings hm hev T j
  obtain ⟨c, hinv, _, hc, hec⟩ := embeddingConjugation hm hev T j e (fun U => (he U).1)
  have hconj : ∀ U, (starRingEnd ℂ).toRatAlgHom.comp (e U) =
      e (subsetConjugation T.card c U) := fun U => (hec U).1
  let p := slotPlaceEquiv g c hinv e hconj
  have hp := slotPlaceEquiv_mult g c hinv e hconj
  refine ⟨g, c, e, p, fun i => ⟨(hg i).2, ?_⟩, fun U => (he U).1,
    fun _ => rfl, slotPlaceEquiv_real_iff g c hinv e hconj, hp,
    slotPlace_tolerance_product p hp N, slotPlace_inactive_weight p hp⟩
  exact distinct _ (j.injective ((hc (g i)).symm.trans (hg i).1))

end RSF
