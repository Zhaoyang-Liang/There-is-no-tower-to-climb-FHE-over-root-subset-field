import Artifact.Support.RootSubsetFields.Reduction
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Coefficient-order maps into fixed fields

For a reduction with distinct roots, every subset with fixed polynomial
coefficients produces an evaluation in the corresponding fixed field.
-/

namespace RSFBase
open Polynomial

/-- The subfield fixed by the d-th power of Frobenius in an algebraically
closed field of characteristic p has p^d elements. -/
theorem card_fixed_iterateFrobenius (F : Type*) [Field F] [IsAlgClosed F]
    (p d : ℕ) [hp : Fact (Nat.Prime p)] [CharP F p] (hd : d ≠ 0) :
    Nat.card ((iterateFrobenius F p d).eqLocusField (RingHom.id F)) = p ^ d := by
  let f : F[X] := X ^ p ^ d - X
  have hn : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hd hp.out.one_lt
  have hs : {x : F | x ^ p ^ d = x} = f.rootSet F := by
    ext x
    rw [mem_rootSet_of_ne hn]
    simp [f, sub_eq_zero]
  change Nat.card ↥{x : F | x ^ p ^ d = x} = _
  rw [hs, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree (galois_poly_separable p _ (dvd_pow (dvd_refl p) hd))
      (IsAlgClosed.splits _)]
  exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hd hp.out.one_lt

end RSFBase

namespace RootSubsetFields
open Polynomial RSFBase

variable {ι E F : Type*} [Field E] [CharZero E] [Field F] [Finite ι]
    [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (α : ι → E) (ρ : (E ≃ₐ[ℚ] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[ℚ] E) i, σ (α i) = α (ρ σ i))
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)
    (T : Finset ι) (q : rootRing α →+* F)
    (hq : Function.Injective (q ∘ rootInRing α))

include hact hinj hfull hq

/-- Distinct invariant subsets give distinct maps into the fixed subfield. -/
theorem exists_injective_fixed_coefficientRing_homs (σ : F →+* F) :
    ∃ e : {U : Set.powersetCard ι T.card //
          (subsetPoly (q ∘ rootInRing α) U.val).map σ = subsetPoly (q ∘ rootInRing α) U.val} →
        (coefficientRing α T →ₐ[ℤ] σ.eqLocusField (RingHom.id F)), Function.Injective e := by
  let v := q ∘ rootInRing α
  let S := {U : Set.powersetCard ι T.card // (subsetPoly v U.val).map σ = subsetPoly v U.val}
  let B := σ.eqLocusField (RingHom.id F)
  let c (n : ℕ) : coefficientRing α T :=
    ⟨coeffIn ℚ α T n, Algebra.subset_adjoin (Set.mem_range_self n)⟩
  have hgen : Algebra.adjoin ℤ (Set.range c) = ⊤ := by
    apply Subalgebra.map_injective (f := (coefficientRing α T).val) Subtype.val_injective
    rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, Subalgebra.range_val]
    rfl
  obtain ⟨e, he⟩ := embeddings_by_subset ρ hact hinj hfull T (AlgHom.id ℚ E)
  choose ψ hψ using fun U : Set.powersetCard ι T.card =>
    exists_rootRing_map α T U.val (e U) (he U).1
  let ev (U : S) := q.toIntAlgHom.comp (ψ U.val)
  have hc (U : S) (n : ℕ) : ev U (c n) = (subsetPoly v U.val.val).coeff n := by
    change q (ψ U.val (c n)) = _
    rw [show ψ U.val (c n) = _ from hψ U.val n, ← Polynomial.coeff_map, map_polyInRootRing]
  have hfix (U : S) : σ.toIntAlgHom.comp (ev U) = ev U := by
    apply AlgHom.ext_of_adjoin_eq_top hgen
    rintro _ ⟨n, rfl⟩
    change σ (ev U (c n)) = ev U (c n)
    rw [hc, ← Polynomial.coeff_map, U.property]
  let lift (U : S) := ((ev U).toRingHom.codRestrict B
    (fun x => DFunLike.congr_fun (hfix U) x)).toIntAlgHom
  refine ⟨lift, fun U V h => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply subsetPoly_injective hq
  ext n
  change (subsetPoly v U.val.val).coeff n = (subsetPoly v V.val.val).coeff n
  rw [← hc, ← hc]
  exact congrArg Subtype.val (DFunLike.congr_fun h (c n))

/-- A subset whose polynomial is fixed by the d-th power of Frobenius
therefore yields an evaluation in the finite field of cardinality p^d. -/
theorem exists_injective_frobenius_coefficientRing_homs [IsAlgClosed F]
    (p d : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hd : d ≠ 0) :
    let v := q ∘ rootInRing α
    ∃ e : {U : Set.powersetCard ι T.card //
          (subsetPoly v U.val).map (iterateFrobenius F p d) = subsetPoly v U.val} →
        (coefficientRing α T →ₐ[ℤ] GaloisField p d), Function.Injective e := by
  let B := (iterateFrobenius F p d).eqLocusField (RingHom.id F)
  let _ := ZMod.algebra B p
  let b := GaloisField.algEquivGaloisField p d (card_fixed_iterateFrobenius F p d hd)
  obtain ⟨e, he⟩ := exists_injective_fixed_coefficientRing_homs α ρ hact hinj hfull T q hq
    (iterateFrobenius F p d)
  refine ⟨fun U => b.toRingEquiv.toRingHom.toIntAlgHom.comp (e U), ?_⟩
  intro U V h
  apply he
  apply AlgHom.ext
  intro x
  exact b.injective (DFunLike.congr_fun h x)

end RootSubsetFields
