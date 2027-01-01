import Artifact.Support.RingTheory.ArtinProduct
import Artifact.Support.RingTheory.LocalArtinProduct

/-! # Simultaneous generating lifts in a finite commutative ring -/

namespace RSFBase
open IsLocalRing

/-- Prescribed generating tuples in the maximal quotients lift to generators
of the ring if no two tuples are related by a field isomorphism and all local
factors have cardinality at most the square of their residue cardinality. -/
theorem exists_generating_lifts_artin {B : Type*} [CommRing B] [Finite B] {k : ℕ}
    (hk : 0 < k)
    (hcard : ∀ i : MaximalSpectrum B,
      Nat.card (B ⧸ i.asIdeal ^ artinExponent B) ≤ Nat.card (B ⧸ i.asIdeal) ^ 2)
    (u : ∀ i : MaximalSpectrum B, Fin k → B ⧸ i.asIdeal)
    (hu : ∀ i, Algebra.adjoin ℤ (Set.range (u i)) = ⊤)
    (hsep : ∀ i j, i ≠ j → ∀ e : (B ⧸ i.asIdeal) ≃+* (B ⧸ j.asIdeal),
      ¬ ∀ a, e (u i a) = u j a) :
    ∃ v : Fin k → B, (∀ i a, Ideal.Quotient.mk i.asIdeal (v a) = u i a) ∧
      Algebra.adjoin ℤ (Set.range v) = ⊤ := by
  let A (i : MaximalSpectrum B) := B ⧸ i.asIdeal ^ artinExponent B
  let ρ (i : MaximalSpectrum B) : ResidueField (A i) ≃+* (B ⧸ i.asIdeal) :=
    artinFactorResidueEquiv i (artinExponent B)
  let w (i : MaximalSpectrum B) := (ρ i).symm ∘ u i
  have hsize (i) : Nat.card (A i) ≤ Nat.card (ResidueField (A i)) ^ 2 := by
    rw [Nat.card_congr (ρ i).toEquiv]
    exact hcard i
  have hgen (i) : Algebra.adjoin ℤ (Set.range (w i)) = ⊤ :=
    adjoin_int_range_eq_top_of_surjective (ρ i).symm.toIntAlgEquiv.toAlgHom
      (ρ i).symm.surjective (hu i)
  have hsep' (i j) (hij : i ≠ j) (e : ResidueField (A i) ≃+* ResidueField (A j))
      (he : ∀ a, e (w i a) = w j a) : False := by
    apply hsep i j hij ((ρ i).symm.trans (e.trans (ρ j)))
    intro a
    exact ((ρ j).symm_apply_eq.mp (he a).symm).symm
  obtain ⟨z, hz, htop⟩ := exists_generating_lifts_pi A hk hsize w hgen hsep'
  let v := (artinProductEquiv B).symm ∘ z
  have hv (a) : artinProductEquiv B (v a) = z a :=
    (artinProductEquiv B).apply_symm_apply _
  refine ⟨v, ?_, (artinProduct_adjoin_eq_top_iff v).mp ?_⟩
  · intro i a
    change ρ i (residue (A i) (artinProductEquiv B (v a) i)) = u i a
    rw [hv, hz]
    exact (ρ i).apply_symm_apply _
  · rwa [show artinProductEquiv B ∘ v = z from funext hv]

end RSFBase
