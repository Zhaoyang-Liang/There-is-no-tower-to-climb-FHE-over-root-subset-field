import Artifact.Support.NumberTheory.MaskMinimum

/-! # Active infinite places and their embeddings -/

noncomputable section
namespace RSFBase
open NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- Expand one representative per place into all its embeddings. -/
def activeEmbeddings (D : Finset (InfinitePlace K)) : Finset (K →+* ℂ) :=
  Finset.univ.filter fun σ => InfinitePlace.mk σ ∈ D

theorem activeEmbeddings_conj (D : Finset (InfinitePlace K)) (σ : K →+* ℂ) :
    conjEmbedding σ ∈ activeEmbeddings D ↔ σ ∈ activeEmbeddings D := by
  simp [activeEmbeddings, show InfinitePlace.mk (conjEmbedding σ) = InfinitePlace.mk σ
    from InfinitePlace.mk_conjugate_eq σ]

theorem activeEmbeddings_card (D : Finset (InfinitePlace K)) :
    (activeEmbeddings D).card = ∑ w ∈ D, w.mult := by
  have ht : ∀ σ ∈ activeEmbeddings D, InfinitePlace.mk σ ∈ D :=
    fun _ h => (Finset.mem_filter.mp h).2
  have h := Finset.sum_fiberwise_of_maps_to (g := InfinitePlace.mk) ht (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← InfinitePlace.card_filter_mk_eq]
  congr 1
  ext σ
  simp only [activeEmbeddings, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_iff_right_of_imp fun he => he.symm ▸ hw

theorem inactiveEmbeddings_card (D : Finset (InfinitePlace K)) :
    (activeEmbeddings D)ᶜ.card = ∑ w ∈ Dᶜ, w.mult := by
  rw [← activeEmbeddings_card]
  congr 1
  ext σ
  simp [activeEmbeddings]

end RSFBase
