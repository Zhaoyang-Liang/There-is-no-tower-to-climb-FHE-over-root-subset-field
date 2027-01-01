import Artifact.Support.NumberTheory.PrimitiveOrder
import Artifact.Support.NumberTheory.OrderReduction
import Artifact.Article.Orders.CoefficientQuotient

/-! # Intermediate orders, primitive elements, and reduction at two -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields NumberField

variable {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card) (hkm : T.card < m)
    {c : ℕ} {d : ℤ} (hc : 0 < c) (hd : Squarefree d)
    (hD : (intTrinomial m).discr = (c : ℤ) ^ 2 * d)
    (A : Subalgebra ℤ (rootField (trinomial m) T))
    (hA : coefficientRing (root (trinomial m)) T ≤ A)
    (hO : A ≤ integralClosure ℤ (rootField (trinomial m) T))

include hm hev hk hA hO in
/-- The first elementary symmetric function is primitive in the root subset
field. Its integral algebra has finite index in every intermediate order. -/
theorem finiteIndexFirstESymm :
    ∃ x : A, x.val = subsetESymmIn ℚ (root (trinomial m)) T 1 ∧
      IntermediateField.adjoin ℚ ({x.val} : Set (rootField (trinomial m) T)) = ⊤ ∧
      Finite (A ⧸ (Algebra.adjoin ℤ ({x} : Set A)).toSubmodule) := by
  let p := trinomial m
  let K := rootField p T
  let _ : NumberField K := NumberField.mk
  let j : A →ₐ[ℤ] 𝓞 K := Subalgebra.inclusion hO
  let _ : Module.Finite ℤ A :=
    Module.Finite.of_injective j.toLinearMap (Subalgebra.inclusion_injective hO)
  have hmem : subsetESymmIn ℚ (root p) T 1 ∈ A := by
    apply hA
    rw [coefficientRing_eq_adjoin_esymm]
    exact Algebra.subset_adjoin ⟨1, ⟨le_rfl, hk⟩, rfl⟩
  let x : A := ⟨_, hmem⟩
  have hx : IntermediateField.adjoin ℚ ({x.val} : Set K) = ⊤ := by
    apply IntermediateField.map_injective K.val
    erw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    exact (primitiveElement p (trinomial_irreducible hm).separable
      (trinomial_full_action hm hev) T).2.symm
  exact ⟨x, rfl, hx, finite_quotient_adjoin_of_primitive A x hx⟩

include hm hev hD in
/-- Every square factor in the trinomial discriminant has odd square root. -/
theorem odd_discriminant_factor : Odd c := by
  have h2 := (trinomialDiscFactor_coprime hm hev).of_mul_right_left.of_mul_right_left
  have hcd : (c : ℤ) ∣ trinomialDiscFactor m := by
    rw [← abs_intTrinomial_discr hm hev, hD, dvd_abs]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  apply Nat.coprime_two_right.mp
  apply Nat.isCoprime_iff_coprime.mp
  simpa using h2.of_isCoprime_of_dvd_left hcd

include hm hev hk hkm hc hd hD hA hO in
/-- The two consecutive additive indices multiply to the explicit full
index. Both are finite and odd. -/
theorem intermediateOrderIndices :
    let u := Subalgebra.inclusion hA
    let v := Subalgebra.inclusion hO
    let n := Nat.card (A ⧸ u.toLinearMap.range)
    let r := Nat.card ((integralClosure ℤ (rootField (trinomial m) T)) ⧸ v.toLinearMap.range)
    n * r = c ^ (m - 2).choose (T.card - 1) ∧ Odd n ∧ Odd r ∧
      Finite (A ⧸ u.toLinearMap.range) ∧
      Finite ((integralClosure ℤ (rootField (trinomial m) T)) ⧸ v.toLinearMap.range) := by
  intro u v n r
  let K := rootField (trinomial m) T
  obtain ⟨i, hi, _, hcard, _⟩ := coefficientOrderQuotient hm hev T hk hkm hc hd hD
  have he : v.comp u = i := by
    apply AlgHom.ext
    intro x
    exact RingOfIntegers.ext (hi x).symm
  have hnr : n * r = c ^ (m - 2).choose (T.card - 1) := by
    have h := algebraIndex_mul u v (Subalgebra.inclusion_injective hO)
    erw [he] at h
    exact h.trans hcard
  have hodd : Odd (n * r) := hnr.symm ▸ (odd_discriminant_factor hm hev hD).pow
  have hn : Odd n := hodd.of_dvd_nat (dvd_mul_right _ _)
  have hr : Odd r := hodd.of_dvd_nat (dvd_mul_left _ _)
  exact ⟨hnr, hn, hr, Nat.finite_of_card_ne_zero (show n ≠ 0 by obtain ⟨_, h⟩ := hn; omega),
    Nat.finite_of_card_ne_zero (show r ≠ 0 by obtain ⟨_, h⟩ := hr; omega)⟩

include hm hev hk hkm hc hd hD hA hO in
/-- The natural reduction map modulo 2 is an isomorphism of integer algebras. -/
theorem coefficientOrderModTwo :
    ∃ e : (coefficientRing (root (trinomial m)) T ⧸
        Ideal.span {(2 : coefficientRing (root (trinomial m)) T)}) ≃ₐ[ℤ]
        (A ⧸ Ideal.span {(2 : A)}),
      ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Subalgebra.inclusion hA x) := by
  have ho := (intermediateOrderIndices hm hev T hk hkm hc hd hD A hA hO).2.1
  simpa only [Nat.cast_ofNat] using! quotientEquiv_of_coprime_index
    (Subalgebra.inclusion hA) (Subalgebra.inclusion_injective hA) 2 ho.coprime_two_right

end RSF
