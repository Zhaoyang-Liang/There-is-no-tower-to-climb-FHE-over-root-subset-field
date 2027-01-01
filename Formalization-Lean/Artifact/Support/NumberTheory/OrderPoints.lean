import Artifact.Support.RingTheory.ArtinGenerators
import Artifact.Support.RingTheory.ArtinCharpoly
import Artifact.Support.RingTheory.ArtinSize
import Artifact.Support.LinearAlgebra.GenericPoints
import Artifact.Support.NumberTheory.ReducedOrderHom
import Artifact.Support.NumberTheory.OrderResidue

/-! # Generation of orders modulo a prime from labelled embedding values -/

namespace RSFBase
open Module Polynomial
open scoped NumberField

variable {I τ J B L : Type*} [Fintype I] [DecidableEq I] [Fintype τ]
    [CommRing B] [Field L] {p r : ℕ} [Fact p.Prime] [Algebra (ZMod p) L]

/-- Assign to every finite field point a distinct label on which the given
coordinates are fixed by the corresponding power of Frobenius. -/
theorem card_ringHom_le_ncard_fixed_labels [IsAlgClosed L]
    (ρ : τ → B →+* L) (hρ : Function.Surjective ρ)
    (x : J → B) (v : τ → J → L) (hv : ∀ t j, ρ t (x j) = v t j)
    {s : ℕ} (hs : 0 < s) :
    Nat.card (B →+* GaloisField p s) ≤
      {t : τ | ∀ j, v t j ^ (p ^ s) = v t j}.ncard := by
  classical
  let _ := Fintype.ofFinite (GaloisField p s)
  let e : GaloisField p s →ₐ[ZMod p] L := IsAlgClosed.lift
  choose t ht using fun f : B →+* GaloisField p s => hρ (e.toRingHom.comp f)
  let S := {t : τ | ∀ j, v t j ^ (p ^ s) = v t j}
  have hmem (f : B →+* GaloisField p s) : t f ∈ S := by
    intro j
    rw [← hv, ht, RingHom.comp_apply, ← map_pow, ← GaloisField.card p s hs.ne',
      Nat.card_eq_fintype_card, FiniteField.pow_card]
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun f => (⟨t f, hmem f⟩ : S)) ?_
  intro f g he
  have h := (ht f).symm.trans ((congrArg ρ (congrArg Subtype.val he)).trans (ht g))
  exact RingHom.ext fun a => e.injective (DFunLike.congr_fun h a)

/-- The multiplicities for a single multiplication operator, applied to
projection idempotents, bound the lengths of all local factors. -/
theorem artinFactor_card_le_of_charpoly [Finite B] [Algebra (ZMod p) B]
    (b : Basis I (ZMod p) B) (ρ : τ → B →+* L)
    (hρ : ∀ x : B, ((Algebra.leftMulMatrix b x).map (algebraMap (ZMod p) L)).charpoly =
        ∏ t, (X - C (ρ t x)))
    (h2 : ∀ f : B →+* L, {t | ρ t = f}.ncard ≤ 2) (i : MaximalSpectrum B) :
    Nat.card (B ⧸ i.asIdeal ^ artinExponent B) ≤ Nat.card (B ⧸ i.asIdeal) ^ 2 :=
  artinFactor_card_le_sq_of_fibers p ρ h2 i (artinFactor_finrank_eq_ncard b ρ hρ i)

variable {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [CharZero Ω]

/-- It suffices to control the multiplicities of reduced embeddings and
count fixed labels. No reducedness of the quotient algebra is assumed. -/
theorem exists_quotient_generators_of_fixed_labels
    (p : ℕ) [Fact p.Prime] [CharP L p] [IsAlgClosed L]
    (A : Subalgebra ℤ K) [IsFractionRing A K] (b : Basis I ℤ A)
    (σ : τ → K →ₐ[ℚ] Ω) (hσ : Function.Injective σ)
    (hc : Fintype.card I = Fintype.card τ) (π : 𝓞 Ω →+* L)
    (x : J → A ⧸ Ideal.span {(p : A)}) (v : τ → J → L)
    (hv : ∀ t j, reducedOrderHom p A b σ π t (x j) = v t j)
    (h2 : ∀ f : (A ⧸ Ideal.span {(p : A)}) →+* L,
      {t | reducedOrderHom p A b σ π t = f}.ncard ≤ 2)
    (hr : 0 < r)
    (hcount : ∀ s : ℕ, 0 < s → {t : τ | ∀ j, v t j ^ (p ^ s) = v t j}.ncard +
      ∑ j ∈ Finset.Ico 1 s, (p ^ j) ^ r ≤ (p ^ s) ^ r) :
    ∃ u : Fin r → A ⧸ Ideal.span {(p : A)}, Algebra.adjoin ℤ (Set.range u) = ⊤ := by
  let _ := Module.Finite.of_basis b
  let _ := Module.Free.of_basis b
  obtain ⟨hfin, hchar⟩ := finite_charP_order_quotient A p
  let _ := quotientModAlgebra p A
  let _ := ZMod.algebra L p
  let ρ := reducedOrderHom p A b σ π
  let d := quotientBasis p b
  have hsur : Function.Surjective ρ :=
    surjective_of_generic_charpoly d ρ (generic_charpoly_reducedOrderHom p A b σ hσ hc π d)
  have hsize := artinFactor_card_le_of_charpoly d ρ
    (charpoly_reducedOrderHom p A b σ hσ hc π) h2
  refine exists_generators_of_all_ringHom_counts _ hr hsize ?_
  intro s hs
  exact (Nat.add_le_add_right (card_ringHom_le_ncard_fixed_labels (p := p) ρ hsur x v hv hs)
    _).trans (hcount s hs)

end RSFBase
