import Artifact.Support.RootSubsetFields.Adjacent
import Artifact.Support.RootSubsetFields.NeighborTrace
import Artifact.Support.RootSubsetFields.NeighborSubstitution

/-! # Weighted trace over the neighbors of a root subset -/

namespace RootSubsetFields
open Polynomial RSFBase

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The pair specifies which selected root to drop and which outside root to insert. -/
abbrev NeighborPair (U : Set.powersetCard ι k) := ↑U.val × ↑(U.valᶜ : Finset ι)

/-- A single replacement preserves the subset size. -/
def neighborSubset (U : Set.powersetCard ι k) (p : NeighborPair U) : Set.powersetCard ι k :=
  ⟨insert p.2.val (U.val.erase p.1.val),
    (neighbor_card p.1.property (Finset.mem_compl.mp p.2.property)).trans U.property⟩

theorem card_neighborPair (U : Set.powersetCard ι k) :
    Fintype.card (NeighborPair U) = k * (Fintype.card ι - k) := by
  simp [NeighborPair, show U.val.card = k from U.property]

/-- Distinct grid coordinates give distinct neighbors. -/
theorem neighborSubset_injective (U : Set.powersetCard ι k) :
    Function.Injective (neighborSubset U) := by
  intro p q he
  have hs : insert p.2.val (U.val.erase p.1.val) = insert q.2.val (U.val.erase q.1.val) :=
    congrArg Subtype.val he
  apply Prod.ext
  · apply Subtype.ext
    have hl := sdiff_neighbor p.1.property (Finset.mem_compl.mp p.2.property)
    rw [hs, sdiff_neighbor q.1.property (Finset.mem_compl.mp q.2.property)] at hl
    exact (Finset.singleton_injective hl).symm
  · apply Subtype.ext
    have hm := Finset.mem_insert_self p.2.val (U.val.erase p.1.val)
    rw [hs] at hm
    exact (Finset.mem_insert.mp hm).resolve_right fun h =>
      (Finset.mem_compl.mp p.2.property) (Finset.mem_erase.mp h).2

variable {E L : Type*} [Field E] [CharZero E] [Field L] [CharZero L]

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The same grid evaluations give the substituted coefficients at neighbors
and the weighted sum of every input under the relative trace. -/
theorem trace_neighborSubstitution (α : ι → E) (T : Finset ι) (hinj : Function.Injective α)
    {f : ℤ[X]} (hf : f.map (algebraMap ℤ E) = subsetPoly α Finset.univ)
    (g h : (coefficientRing α T)[X])
    (hg : g.map (algebraMap (coefficientRing α T) E) = subsetPoly α T)
    (hmg : g.Monic) (hmh : h.Monic) (hp : g * h = f.map (algebraMap ℤ (coefficientRing α T)))
    (φ : coefficientRing α T →+* TwoRoot.Quotient g h)
    (hφ : g.map φ = TwoRoot.replacement g h)
    (j : E →ₐ[ℚ] L) (e : Set.powersetCard ι T.card → (subsetField ℚ α T →ₐ[ℚ] L))
    (he : ∀ U n, e U (coeffIn ℚ α T n) = j ((subsetPoly α U.val).coeff n))
    (U : Set.powersetCard ι T.card) :
    ∃ w : NeighborPair U → (TwoRoot.Quotient g h →+* L),
      (∀ p (r : coefficientRing α T),
        w p (algebraMap (coefficientRing α T) (TwoRoot.Quotient g h) r) = e U r.val) ∧
      (∀ p, w p (TwoRoot.generator g h false) = j (α p.1)) ∧
      (∀ p, w p (TwoRoot.generator g h true) = j (α p.2)) ∧
      (∀ p x, w p (φ x) = e (neighborSubset U p) x.val) ∧
      (∀ x z, e U (Algebra.trace (coefficientRing α T) (TwoRoot.Quotient g h) (z * φ x)).val =
        ∑ p, w p z * e (neighborSubset U p) x.val) := by
  obtain ⟨w, hw, h₀, h₁, htr⟩ := exists_neighbor_evaluations α T hinj hf g h hg hmg hmh hp
    j U.val (e U) (he U)
  have hsub (p : NeighborPair U) (x : coefficientRing α T) :
      w p (φ x) = e (neighborSubset U p) x.val :=
    eval_neighborSubstitution α T g h hg φ hφ j U.val (e U) (he U) p.1.property
      (Finset.mem_compl.mp p.2.property) (e (neighborSubset U p)) (he (neighborSubset U p))
      (w p) (hw p) (h₀ p) (h₁ p) x
  refine ⟨w, hw, h₀, h₁, hsub, fun x z => ?_⟩
  rw [htr]
  exact Finset.sum_congr rfl fun p _ => by rw [map_mul, hsub]

end RootSubsetFields
