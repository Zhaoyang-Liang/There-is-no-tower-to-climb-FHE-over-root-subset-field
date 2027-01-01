import Artifact.Support.NumberTheory.QuotientCharacteristic
import Artifact.Support.NumberTheory.FiniteFieldReduction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Finite reductions of orders and residue maps -/

namespace RSFBase
open NumberField

/-- Reducing a finite free integral algebra of rank n modulo d gives d^n elements. -/
theorem order_quotient_card (A : Type*) [CommRing A] [Module.Free ℤ A] [Module.Finite ℤ A]
    (d : ℕ) [NeZero d] :
    Nat.card (A ⧸ Ideal.span {(d : A)}) = d ^ Module.finrank ℤ A := by
  let _ := quotientModAlgebra d A
  exact (Nat.card_congr (modNEquivQuotient d (A := A)).toEquiv).symm.trans (ModN.natCard_eq A d)

/-- For an order and a rational prime, the reduced ring is finite and has
characteristic exactly p. This also covers orders that are not maximal. -/
theorem finite_charP_order_quotient (A : Type*) [CommRing A] [Nontrivial A] [Module.Free ℤ A]
    [Module.Finite ℤ A] (p : ℕ) [hp : Fact p.Prime] :
    Finite (A ⧸ Ideal.span {(p : A)}) ∧ CharP (A ⧸ Ideal.span {(p : A)}) p := by
  have hcard : 1 < Nat.card (A ⧸ Ideal.span {(p : A)}) := by
    rw [order_quotient_card]
    exact one_lt_pow₀ hp.out.one_lt Module.finrank_pos.ne'
  have hfin := Nat.finite_of_card_ne_zero (Nat.ne_of_gt (Nat.zero_lt_one.trans hcard))
  let _ : Nontrivial (A ⧸ Ideal.span {(p : A)}) :=
    not_subsingleton_iff_nontrivial.mp fun _ => hcard.ne' Nat.card_unique
  refine ⟨hfin, (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : A)})) p,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- Reduction modulo a prime above p followed by an embedding of its
residue field into a prescribed algebraically closed field. -/
theorem exists_order_reduction (A : Type*) [CommRing A] [IsDomain A] [CharZero A]
    [Module.Finite ℤ A] (p : ℕ) [hp : Fact p.Prime]
    (L : Type*) [Field L] [CharP L p] [IsAlgClosed L] :
    Nonempty (A →+* L) := by
  obtain ⟨P, hP, hpP⟩ := exists_maximal_over_prime (R := A) p
  let _ : Field (A ⧸ P) := Ideal.Quotient.field P
  let _ : CharP (A ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hpP))
  have hle : Ideal.span {(p : A)} ≤ P := by rwa [Ideal.span_singleton_le_iff_mem]
  let _ := (finite_charP_order_quotient A p).1
  let _ : Finite (A ⧸ P) := Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)
  let _ := ZMod.algebra (A ⧸ P) p
  let _ := ZMod.algebra L p
  let _ : Module.Finite (ZMod p) (A ⧸ P) := Module.Finite.of_finite
  let e : (A ⧸ P) →ₐ[ZMod p] L := IsAlgClosed.lift
  exact ⟨e.toRingHom.comp (Ideal.Quotient.mk P)⟩

/-- Every number field admits reduction of its ring of integers to the
algebraic closure of the prime field. -/
theorem exists_ringOfIntegers_reduction (Ω : Type*) [Field Ω] [NumberField Ω]
    (p : ℕ) [Fact p.Prime] : Nonempty (𝓞 Ω →+* AlgebraicClosure (ZMod p)) :=
  exists_order_reduction (𝓞 Ω) p _

end RSFBase
