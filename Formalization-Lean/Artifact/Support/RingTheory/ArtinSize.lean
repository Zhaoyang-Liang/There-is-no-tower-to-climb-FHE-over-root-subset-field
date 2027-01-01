import Artifact.Support.RingTheory.ArtinProduct
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-! # Bounding sizes of Artinian factors by multiplicities of field-valued points -/

namespace RSFBase
open Module

variable {B L τ : Type*} [CommRing B] [Finite B] [Field L] [Finite τ]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] [Algebra (ZMod p) L]

/-- A family of field-valued points with fibers of size at most d has at
most d times the quotient dimension many indices with any specified kernel.
The target field need not contain every embedding of the residue field. -/
theorem ncard_ker_le_finrank_mul (ρ : τ → B →+* L) {d : ℕ}
    (hf : ∀ x : B →+* L, {t | ρ t = x}.ncard ≤ d) (I : Ideal B) :
    {t | RingHom.ker (ρ t) = I}.ncard ≤ finrank (ZMod p) (B ⧸ I) * d := by
  let E := (B ⧸ I) →ₐ[ZMod p] L
  let _ := Fintype.ofFinite E
  let π := Ideal.Quotient.mk I
  let s (e : E) := {t | ρ t = e.toRingHom.comp π}
  have hsub : {t | RingHom.ker (ρ t) = I} ⊆ ⋃ e, s e := by
    intro t ht
    change RingHom.ker (ρ t) = I at ht
    have hker (a : B) (ha : a ∈ I) : ρ t a = 0 :=
      RingHom.mem_ker.mp (ht.symm ▸ ha)
    let f := Ideal.Quotient.lift I (ρ t) hker
    let e : E := { f with
      commutes' := fun x => DFunLike.congr_fun
        (RingHom.ext_zmod (f.comp (algebraMap (ZMod p) (B ⧸ I))) (algebraMap (ZMod p) L)) x }
    exact Set.mem_iUnion.mpr ⟨e, (Ideal.Quotient.lift_comp_mk I (ρ t) hker).symm⟩
  calc
    _ ≤ (⋃ e, s e).ncard := Set.ncard_le_ncard hsub
    _ ≤ ∑ e, (s e).ncard := Set.ncard_iUnion_le_of_fintype s
    _ ≤ ∑ _e : E, d := Finset.sum_le_sum (fun e _ => hf (e.toRingHom.comp π))
    _ = Nat.card E * d := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right d (card_algHom_le_finrank (ZMod p) (B ⧸ I) L)

/-- When the local dimension equals its number of point labels, multiplicity
at most two bounds the factor cardinality by the squared residue cardinality. -/
theorem artinFactor_card_le_sq_of_fibers (ρ : τ → B →+* L)
    (h2 : ∀ x : B →+* L, {t | ρ t = x}.ncard ≤ 2) (i : MaximalSpectrum B)
    (hn : finrank (ZMod p) (B ⧸ i.asIdeal ^ artinExponent B) =
      {t | RingHom.ker (ρ t) = i.asIdeal}.ncard) :
    Nat.card (B ⧸ i.asIdeal ^ artinExponent B) ≤ Nat.card (B ⧸ i.asIdeal) ^ 2 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := B ⧸ i.asIdeal ^ artinExponent B),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := B ⧸ i.asIdeal), ← pow_mul, hn]
  exact Nat.pow_le_pow_right Nat.card_pos (ncard_ker_le_finrank_mul p ρ h2 i.asIdeal)

end RSFBase
