import Artifact.Article.Bases.DividedQuotient
import Artifact.Article.Orders.ModifiedBasis
import Artifact.Article.Carry.Translation
import Artifact.Article.Orders.Resultant
import Artifact.Support.NumberTheory.DividedBasis
import Artifact.Support.Polynomial.RemainderDivisibility

/-! # The explicit integral basis and the index of the coefficient order

The proof of maximality uses the squarefree trace criterion. This keeps
the argument over the integers without a separate rank calculation at
each prime of the field discriminant.
-/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Polynomial Module NumberField Set

variable {m : ℕ}

/-- The two displayed bases and two generators of the ring of integers as an
order module, for any shift satisfying the congruence in the paper. -/
theorem explicitIntegralBasis (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card)
    {c : ℕ} {d r : ℤ} (hc : 0 < c) (hd : Squarefree d)
    (hD : (intTrinomial m).discr = (c : ℤ) ^ 2 * d)
    (hr : ((m : ℤ) - 1) * r ≡ 2 * m [ZMOD trinomialDiscFactor m])
    {g q : (coefficientRing (root (trinomial m)) T)[X]}
    (hg : g.map (algebraMap (coefficientRing (root (trinomial m)) T)
      (trinomial m).SplittingField) = subsetPoly (root (trinomial m)) T)
    (hgq : g * q = (intTrinomial m).map (algebraMap ℤ (coefficientRing (root (trinomial m)) T))) :
    let A := coefficientRing (root (trinomial m)) T
    let K := rootField (trinomial m) T
    let _ : NumberField K := NumberField.mk
    let F := ((intTrinomial m).comp (X + C r)).map (algebraMap ℤ A)
    let G := g.comp (X + C (r : A))
    let H := q.comp (X + C (r : A))
    let η := A.val (G.coeff 1 * H.coeff 0) / c
    ∃ (B : Basis (powersetCard (Fin m) T.card) ℤ A)
      (E : Basis (powersetCard (Fin m) T.card) ℤ (𝓞 K)),
      (∀ J, B J = remainderMinor F G J) ∧
      (∀ J, (E J : K) = if J ∈ dividedIndices hm T.card then
        (B J).val / (c : K) else (B J).val) ∧
      (∀ x : K, IsIntegral ℤ x ↔ ∃ a b : A, x = a.val + η * b.val) ∧
      η ^ 2 ∈ A := by
  intro A K inst F G H η
  let _ : IsFractionRing A K := coefficientRing_fraction _ _
  obtain ⟨B, hB⟩ := modifiedBasis hm hev T r g hg
  have hi : Function.Injective (algebraMap A (trinomial m).SplittingField) :=
    fun _ _ e => Subtype.ext (Subtype.ext e)
  have hgm : g.Monic := monic_of_injective hi (hg.symm ▸ subsetPoly_monic _ _)
  have hG : G.Monic := hgm.comp_X_add_C _
  obtain ⟨hF, u, v, h0, h1⟩ := trinomial_translate_factorization hgq hm hev hr hD
  have hdisc : Algebra.discr ℤ B = ((c : ℤ) ^ 2 * d) ^ (dividedIndices hm T.card).card := by
    rw [coefficientRing_discr hm hev T hk B, hD, card_dividedIndices hm hk]
  have hJ (J : powersetCard (Fin m) T.card) (hj : J ∈ dividedIndices hm T.card) :
      B J ∈ Ideal.span {G.coeff 1 * H.coeff 0, F.coeff 0} := by
    obtain ⟨hmax, hmin⟩ := (Finset.mem_filter.mp hj).2
    rw [hB]
    apply remainderMinor_mem_span F G H hF hG
    · intro j hj hz
      have heq : j = (⟨0, by omega⟩ : Fin m) := Fin.ext hz
      exact hmin (heq ▸ hj)
    · exact ⟨_, hmax, Nat.sub_add_cancel (by omega)⟩
  obtain ⟨⟨E, hE⟩, hgen, hs⟩ := dividedBasis_of_factorization A B (dividedIndices hm T.card)
    hc hd hF h0 h1 hdisc hJ
  exact ⟨B, E, hB, hE, hgen, hs⟩

end RSF
