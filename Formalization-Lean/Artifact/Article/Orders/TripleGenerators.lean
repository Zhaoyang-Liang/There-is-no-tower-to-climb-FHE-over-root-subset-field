import Artifact.Article.Orders.PowerTwoGenerators
import Artifact.Article.Arithmetic.TripleReduction
import Artifact.Support.RootSubsetFields.FixedReduction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The obstruction to one generator for triples of 74 roots -/

namespace RSF
open RootSubsetFields RSFBase Polynomial

/-- Reducing the trinomial at a prime above two, then passing to an
algebraic closure, gives a labelled splitting of X^m - X with distinct roots. -/
theorem trinomial_reduction_at_two {m : ℕ} (hm : 2 ≤ m) (hev : Even m) :
    let α := root (trinomial m)
    ∃ (F : Type) (_hF : Field F) (_h2 : CharP F 2) (_hac : IsAlgClosed F)
      (q : rootRing α →+* F),
      let v : Roots (trinomial m) → F := q ∘ rootInRing α
      Function.Injective v ∧ subsetPoly v Finset.univ = (X : F[X]) ^ m - X := by
  intro α
  have : Module.Finite ℤ (rootRing α) := by
    refine rootRing_finite α fun i => ⟨_, intTrinomial_monic hm, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ, intTrinomial_map]
    exact (Polynomial.mem_rootSet.mp i.property).2
  obtain ⟨P, hP, hpP⟩ := exists_maximal_over_prime (R := rootRing α) 2
  let _ := Ideal.Quotient.field P
  let F := AlgebraicClosure (rootRing α ⧸ P)
  let q := (algebraMap (rootRing α ⧸ P) F).comp (Ideal.Quotient.mk P)
  have h2 : q 2 = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
      (show (2 : rootRing α) ∈ P by simpa only [Nat.cast_ofNat] using hpP), map_zero]
  have hchar : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (by simpa only [Nat.cast_ofNat, map_ofNat] using h2)
  let v := q ∘ rootInRing α
  have hprod : (∏ i, (X - C (v i))) = X ^ m - X := by
    change subsetPoly v Finset.univ = _
    rw [show subsetPoly v Finset.univ = _ from (map_polyInRootRing α q Finset.univ).symm,
      polyInRootRing_eq α (intTrinomial_all_roots hm)]
    have htwo : algebraMap ℤ (rootRing α) 2 = 2 := map_ofNat _ _
    simp only [intTrinomial, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      map_X, map_C, htwo, h2, map_zero, add_zero]
  refine ⟨F, inferInstance, hchar, inferInstance, q, ?_, hprod⟩
  apply separable_prod_X_sub_C_iff.mp
  change (∏ i, (X - C (v i))).Separable
  rw [hprod]
  exact galois_poly_separable 2 m hev.two_dvd

variable (T : Finset (Roots (trinomial 74))) (hk : T.card = 3)

include hk

/-- The stable triples give at least 24 distinct maps of the coefficient
ring into the field of eight elements. -/
theorem coefficientRing_triples74_homs :
    ∃ e : Fin 24 → (coefficientRing (root (trinomial 74)) T →ₐ[ℤ] GaloisField 2 3),
      Function.Injective e := by
  classical
  have hm : 2 ≤ 74 := by decide
  have hev : Even 74 := by decide
  let _ : (trinomial 74).IsSplittingField ℚ (trinomial 74).SplittingField :=
    Polynomial.IsSplittingField.splittingField (trinomial 74)
  let _ : IsGalois ℚ (trinomial 74).SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  obtain ⟨F, hF, hchar, hac, q, hv, hprod⟩ := trinomial_reduction_at_two hm hev
  let v : Roots (trinomial 74) → F := fun i => q (rootInRing (root (trinomial 74)) i)
  let S := {U : Set.powersetCard (Roots (trinomial 74)) T.card //
    (subsetPoly v U.val).map (iterateFrobenius F 2 3) = subsetPoly v U.val}
  have hs : Fintype.card (Fin 24) ≤ Fintype.card S := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    unfold S
    rw [hk]
    exact stable_triples_pow74_lower v hprod hv (root_count hm)
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le hs
  obtain ⟨e, he⟩ := exists_injective_frobenius_coefficientRing_homs _ _
    (acts (trinomial 74)) (distinct _) (trinomial_full_action hm hev) T q hv 2 3 (by decide)
  exact ⟨e ∘ t, he.comp t.injective⟩

variable (A : Subalgebra ℤ (rootField (trinomial 74) T))
    (hA : coefficientRing (root (trinomial 74)) T ≤ A)
    (hO : A ≤ integralClosure ℤ (rootField (trinomial 74) T))

include hA hO

/-- All 24 maps extend across every intermediate order. -/
theorem intermediateOrder_triples74_homs :
    ∃ e : Fin 24 → (A →ₐ[ℤ] GaloisField 2 3), Function.Injective e := by
  let R := coefficientRing (root (trinomial 74)) T
  have hm : 2 ≤ 74 := by decide
  have hev : Even 74 := by decide
  obtain ⟨c, d, hc, hd, hD⟩ := exists_trinomial_discr_factorization hm hev
  have he : ∃ e : (R ⧸ Ideal.span {((2 : ℕ) : R)}) ≃ₐ[ℤ] (A ⧸ Ideal.span {((2 : ℕ) : A)}),
      ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Subalgebra.inclusion hA x) := by
    simpa only [Nat.cast_ofNat] using! coefficientOrderModTwo hm hev T (by omega) (by omega)
      hc hd hD A hA hO
  obtain ⟨e, he⟩ := he
  obtain ⟨L, _, hL⟩ := exists_extend_algHom_of_quotient_equiv (F := GaloisField 2 3)
    2 (Subalgebra.inclusion hA) e he
  obtain ⟨φ, hφ⟩ := coefficientRing_triples74_homs T hk
  exact ⟨L ∘ φ, hL.comp hφ⟩

/-- A single generator would have only eight possible values under the
24 distinct evaluations, so every generating family has at least two elements. -/
theorem intermediateOrder_triples74_two_le {r : ℕ}
    (hgen : ∃ v : Fin r → A, Algebra.adjoin ℤ (Set.range v) = ⊤) : 2 ≤ r := by
  obtain ⟨v, hv⟩ := hgen
  obtain ⟨φ, hφ⟩ := intermediateOrder_triples74_homs T hk A hA hO
  have hc : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by decide)
  have H := clog_le_of_algHom_injective v hv (show 1 < 8 by decide) hc φ hφ
  rwa [Nat.card_fin, show Nat.clog 8 24 = 2 by decide] at H

end RSF
