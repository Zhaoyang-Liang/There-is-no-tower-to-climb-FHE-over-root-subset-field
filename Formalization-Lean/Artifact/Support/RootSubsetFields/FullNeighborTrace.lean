import Artifact.Support.RootSubsetFields.WeightedNeighborTrace

/-! # Simultaneous root substitution and trace for a full symmetric action -/

namespace RootSubsetFields
open Polynomial RSFBase

variable {ι E L : Type*} [Fintype ι] [DecidableEq ι]
  [Field E] [CharZero E] [Field L] [CharZero L]

set_option synthInstance.maxHeartbeats 100000 in
/-- A single substitution on the coefficient order realizes every neighboring
embedding. The same grid of evaluations evaluates the trace for all weights
and inputs. The two generators of the grid algebra select the ordered pair. -/
def HasNeighborTrace (α : ι → E) (T : Finset ι) (f : ℤ[X]) (j : E →ₐ[ℚ] L) : Prop :=
  let R := coefficientRing α T
  let K := subsetField ℚ α T
  ∃ g h : R[X],
    g.map (algebraMap R E) = subsetPoly α T ∧
    h.map (algebraMap R E) = subsetPoly α Tᶜ ∧
    g.Monic ∧ h.Monic ∧ g.natDegree = T.card ∧ h.natDegree = Nat.card ι - T.card ∧
    h = f.map (algebraMap ℤ R) /ₘ g ∧ g * h = f.map (algebraMap ℤ R) ∧
    ∃ e : Set.powersetCard ι T.card ≃ (K →ₐ[ℚ] L),
      (∀ U n, e U (coeffIn ℚ α T n) = j ((subsetPoly α U.val).coeff n)) ∧
      ∃ φ : R →+* TwoRoot.Quotient g h,
        g.map φ = TwoRoot.replacement g h ∧
        (∀ ψ : R →+* TwoRoot.Quotient g h, g.map ψ = TwoRoot.replacement g h → ψ = φ) ∧
        ∀ U : Set.powersetCard ι T.card,
          ∃ w : NeighborPair U → (TwoRoot.Quotient g h →+* L),
            (∀ p (r : R), w p (algebraMap R (TwoRoot.Quotient g h) r) = e U r.val) ∧
            (∀ p, w p (TwoRoot.generator g h false) = j (α p.1)) ∧
            (∀ p, w p (TwoRoot.generator g h true) = j (α p.2)) ∧
            (∀ p x, w p (φ x) = e (neighborSubset U p) x.val) ∧
            (∀ x z, e U (Algebra.trace R (TwoRoot.Quotient g h) (z * φ x)).val =
              ∑ p, w p z * e (neighborSubset U p) x.val)

/-- Full symmetry supplies the substitution, while the embedding identity
for traces only needs distinct roots and the factorization. -/
theorem neighborTrace_of_full_action [FiniteDimensional ℚ E] [IsGalois ℚ E]
    {α : ι → E} (ρ : (E ≃ₐ[ℚ] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[ℚ] E) i, σ (α i) = α (ρ σ i))
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)
    {f : ℤ[X]} (hf : f.map (algebraMap ℤ E) = subsetPoly α Finset.univ)
    {T : Finset ι} {i l : ι} (hi : i ∈ T) (hl : l ∉ T) (j : E →ₐ[ℚ] L) :
    HasNeighborTrace α T f j := by
  obtain ⟨g, h, hg, hh, hmg, hmh, hdg, hdh, hq, hp⟩ := exists_subsetPoly_factors α T hf
  obtain ⟨e, he⟩ := embeddings_by_subset ρ hact hinj hfull T j
  obtain ⟨φ, hφ, hu⟩ :=
    existsUnique_neighborSubstitution α T g h hg hh ρ hact hinj hfull hi hl
  exact ⟨g, h, hg, hh, hmg, hmh, hdg, hdh, hq, hp, e, (fun U => (he U).1), φ, hφ, hu,
    trace_neighborSubstitution α T hinj hf g h hg hmg hmh hp φ hφ j e (fun U => (he U).1)⟩

end RootSubsetFields
