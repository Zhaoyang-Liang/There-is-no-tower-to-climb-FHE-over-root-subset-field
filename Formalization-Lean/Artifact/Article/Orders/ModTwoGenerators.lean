import Artifact.Support.RootSubsetFields.ElementaryGenerators
import Artifact.Article.Orders.OrderReduction

/-! # Elementary generators modulo two for every intermediate order -/

noncomputable section
namespace RSF
open RootSubsetFields

variable {m : ℕ}


/-- The k elementary symmetric coordinates reduce to generators of A/2A. -/
theorem adjoin_esymm_mod_two (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card) (hkm : T.card < m)
    (A : Subalgebra ℤ (rootField (trinomial m) T))
    (hA : coefficientRing (root (trinomial m)) T ≤ A)
    (hO : A ≤ integralClosure ℤ (rootField (trinomial m) T)) :
    let q := Ideal.Quotient.mkₐ ℤ (Ideal.span {(2 : A)})
    Algebra.adjoin ℤ (Set.range (fun i =>
      q (Subalgebra.inclusion hA (coefficientESymm (root (trinomial m)) T i)))) = ⊤ := by
  intro q
  obtain ⟨c, d, hc, hd, hD⟩ := exists_trinomial_discr_factorization hm hev
  obtain ⟨e, he⟩ := coefficientOrderModTwo hm hev T hk hkm hc hd hD A hA hO
  refine adjoin_map_coefficientESymm_eq_top _ T (q.comp (Subalgebra.inclusion hA)) ?_
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨x, (he x).symm⟩

end RSF
