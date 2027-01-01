import Artifact.Support.RootSubsetFields.NeighborMomentReindex

/-! # Transporting the entire substitution and trace grid to ordered labels -/

noncomputable section
namespace RootSubsetFields
open RSFBase Set Polynomial

variable {m k : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A relabeling bijects both the selected and the unselected roots. -/
def neighborPairEquiv (g : I ≃ J) (U : powersetCard I k) :
    NeighborPair U ≃ NeighborPair (powersetCard.map k g.toEmbedding U) :=
  Equiv.prodCongr
    (g.subtypeEquiv fun _ => (Finset.mem_map' g.toEmbedding).symm)
    (g.subtypeEquiv fun _ => by
      rw [Finset.mem_compl, Finset.mem_compl]
      exact not_congr (Finset.mem_map' g.toEmbedding).symm)

theorem neighborSubset_equiv (g : I ≃ J) (U : powersetCard I k) (p : NeighborPair U) :
    neighborSubset (powersetCard.map k g.toEmbedding U) (neighborPairEquiv g U p) =
      powersetCard.map k g.toEmbedding (neighborSubset U p) := by
  apply Subtype.ext
  change insert (g p.2) ((U.val.map g.toEmbedding).erase (g p.1)) =
    (insert p.2.val (U.val.erase p.1.val)).map g.toEmbedding
  rw [Finset.map_insert, Finset.map_erase]
  rfl

variable {E L : Type*} [Field E] [CharZero E] [Field L] [CharZero L]
    {α : I → E} {T : Finset I} {j : E →ₐ[ℚ] L} {f : ℤ[X]}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Keep the same two polynomials, substitution and coefficient map, and
relabel each directed edge by a bijection. The prescribed ordered embeddings
therefore compute the very same trace sum as the original embeddings. -/
theorem HasNeighborTrace.reindex (htr : HasNeighborTrace α T f j)
    (t : Fin k ↪ I) (ht : Finset.univ.map t = T) (g : Fin m ≃ I)
    (d : powersetCard (Fin m) k → (subsetField ℚ α T →ₐ[ℚ] L))
    (hd : ∀ U, ∃ ρ : E →ₐ[ℚ] L, (∀ y, d U y = ρ y.val) ∧
      ∀ i, ρ (α (t i)) = j (α (g (powersetCard.ofFinEmbEquiv.symm U i)))) :
    let R := coefficientRing α T
    let v := j ∘ α ∘ g
    ∃ u q : R[X],
      u.map (algebraMap R E) = subsetPoly α T ∧ q.map (algebraMap R E) = subsetPoly α Tᶜ ∧
      u.Monic ∧ q.Monic ∧ u.natDegree = k ∧ q.natDegree = m - k ∧
      q = f.map (algebraMap ℤ R) /ₘ u ∧ u * q = f.map (algebraMap ℤ R) ∧
      ∃ (σ : R →+* TwoRoot.Quotient u q)
        (grid : ∀ U : powersetCard (Fin m) k, NeighborPair U → (TwoRoot.Quotient u q →+* L)),
        u.map σ = TwoRoot.replacement u q ∧
        (∀ U p (x : R), grid U p (algebraMap R (TwoRoot.Quotient u q) x) = d U x.val) ∧
        (∀ U p, grid U p (TwoRoot.generator u q false) = v p.1) ∧
        (∀ U p, grid U p (TwoRoot.generator u q true) = v p.2) ∧
        (∀ U p x, grid U p (σ x) = d (neighborSubset U p) x.val) ∧
        ∀ U (x : R) z, d U (Algebra.trace R (TwoRoot.Quotient u q) (z * σ x)).val =
          ∑ p, grid U p z * d (neighborSubset U p) x.val := by
  have hk : T.card = k := by
    rw [← ht, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  subst k
  intro R v
  obtain ⟨u, q, hu, hq, hmu, hmq, hdu, hdq, hdiv, hmul, e, he, σ, hσ, _, hw⟩ := htr
  let S := powersetCard.map T.card g.toEmbedding
  have heq (U : powersetCard (Fin m) T.card) : d U = e (S U) := by
    obtain ⟨ρ, hρ, hroot⟩ := hd U
    exact ordered_eval_eq t ht g he U (d U) ρ hρ hroot
  have hm : Nat.card I = m := (Nat.card_congr g).symm.trans (Nat.card_fin m)
  rw [hm] at hdq
  choose w hw' using hw
  let grid := fun U p => w (S U) (neighborPairEquiv g U p)
  refine ⟨u, q, hu, hq, hmu, hmq, hdu, hdq, hdiv, hmul, σ, grid, hσ, ?_, ?_, ?_, ?_, ?_⟩
  · intro U p x
    rw [heq]
    exact (hw' (S U)).1 _ x
  · exact fun U p => (hw' (S U)).2.1 (neighborPairEquiv g U p)
  · exact fun U p => (hw' (S U)).2.2.1 (neighborPairEquiv g U p)
  · intro U p x
    rw [heq, show S (neighborSubset U p) = _ from (neighborSubset_equiv g U p).symm]
    exact (hw' (S U)).2.2.2.1 _ x
  · intro U x z
    rw [heq, (hw' (S U)).2.2.2.2 x z, ← (neighborPairEquiv g U).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [heq, show S (neighborSubset U p) = _ from (neighborSubset_equiv g U p).symm]

end RootSubsetFields
