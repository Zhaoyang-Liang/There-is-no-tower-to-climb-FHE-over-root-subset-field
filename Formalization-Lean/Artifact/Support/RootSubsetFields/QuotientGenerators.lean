import Artifact.Support.NumberTheory.OrderPoints
import Artifact.Support.RootSubsetFields.ReducedCoefficients
import Artifact.Support.RootSubsetFields.FiberCount

/-! # Generating intermediate orders using fixed root subsets -/

namespace RootSubsetFields
open RSFBase Module Polynomial
open scoped NumberField

variable {ι E L : Type*} [Field E] [CharZero E] [Field L]
    {α : ι → E} {T : Finset ι}

/-- Every overring of the coefficient ring in its ambient field still has
the whole subset field as its fraction field. -/
theorem fractionRing_of_coefficientRing_le (A : Subalgebra ℤ (subsetField ℚ α T))
    (hA : coefficientRing α T ≤ A) : IsFractionRing A (subsetField ℚ α T) := by
  let _ := coefficientRing_fraction α T
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x, y, _, hxy⟩ := IsFractionRing.div_surjective (coefficientRing α T) z
  exact ⟨Subalgebra.inclusion hA x, Subalgebra.inclusion hA y, hxy.symm⟩

variable [Fintype ι]

/-- A collision between two full order homomorphisms forces a collision
of their subset polynomials. This also holds for nonmaximal orders. -/
theorem hom_fiber_le_of_subset_coefficients {B : Type*} [CommRing B] {k : ℕ}
    {β : ι → L} (hβ : Nat.card ι ≤ (Set.range β).ncard + 1)
    (ρ : Set.powersetCard ι k → B →+* L) (x : ℕ → B)
    (hx : ∀ U n, ρ U (x n) = (subsetPoly β U.val).coeff n)
    (f : B →+* L) : {U | ρ U = f}.ncard ≤ 2 := by
  by_cases h : ∃ U, ρ U = f
  · obtain ⟨V, rfl⟩ := h
    apply le_trans _ (subsetPoly_fiber_ncard_le_two hβ k (subsetPoly β V.val))
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro U hU
    change ρ U = ρ V at hU
    change subsetPoly β U.val = _
    ext n
    rw [← hx, ← hx, hU]
  · have he : {U | ρ U = f} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun U hU => h ⟨U, hU⟩)
    simp [he]

variable [FiniteDimensional ℚ E] [IsGalois ℚ E]

/-- An orbit count on labelled subsets suffices for every intermediate order
at once. A double root is allowed and is counted with its two labels. -/
theorem quotient_generators_of_fixed_subsets
    (ρ : (E ≃ₐ[ℚ] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[ℚ] E) i, σ (α i) = α (ρ σ i))
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)
    (hα : ∀ i, IsIntegral ℤ (α i)) (T : Finset ι)
    (A : Subalgebra ℤ (subsetField ℚ α T))
    (hA : coefficientRing α T ≤ A) (hO : A ≤ integralClosure ℤ (subsetField ℚ α T))
    (p : ℕ) [Fact p.Prime] [CharP L p] [IsAlgClosed L]
    (π : 𝓞 E →+* L) {r : ℕ} (hr : 0 < r)
    (hβ : Nat.card ι ≤ (Set.range (reducedRoot α hα π)).ncard + 1)
    (hcount : ∀ s : ℕ, 0 < s →
      {U : Set.powersetCard ι T.card | ∀ n,
        (subsetPoly (reducedRoot α hα π) U.val).coeff n ^ (p ^ s) =
        (subsetPoly (reducedRoot α hα π) U.val).coeff n}.ncard +
        ∑ j ∈ Finset.Ico 1 s, (p ^ j) ^ r ≤ (p ^ s) ^ r) :
    ∃ u : Fin r → A ⧸ Ideal.span {(p : A)}, Algebra.adjoin ℤ (Set.range u) = ⊤ := by
  classical
  let K := subsetField ℚ α T
  let _ : NumberField K := NumberField.mk
  let _ := fractionRing_of_coefficientRing_le A hA
  let j : A →ₐ[ℤ] 𝓞 K := Subalgebra.inclusion hO
  let _ : Module.Finite ℤ A :=
    Module.Finite.of_injective j.toLinearMap (Subalgebra.inclusion_injective hO)
  let b := Module.Free.chooseBasis ℤ A
  obtain ⟨σ, hσ⟩ := embeddings_by_subset ρ hact hinj hfull T (AlgHom.id ℚ E)
  have hc : Fintype.card (Module.Free.ChooseBasisIndex ℤ A) =
      Fintype.card (Set.powersetCard ι T.card) := by
    rw [← Module.finrank_eq_card_basis b, ← IsFractionRing.finrank_eq ℤ ℚ A K,
      ← Nat.card_eq_fintype_card, Set.powersetCard.card]
    exact subsetField_degree ρ hact hinj hfull T
  obtain ⟨x, hx⟩ := exists_reduced_subset_coefficients α hα π p T A hA b σ
    (fun U n => (hσ U).1 n)
  exact exists_quotient_generators_of_fixed_labels p A b σ σ.injective hc π x
    (fun U => (subsetPoly (reducedRoot α hα π) U.val).coeff) hx
    (hom_fiber_le_of_subset_coefficients hβ _ x hx) hr hcount

end RootSubsetFields
