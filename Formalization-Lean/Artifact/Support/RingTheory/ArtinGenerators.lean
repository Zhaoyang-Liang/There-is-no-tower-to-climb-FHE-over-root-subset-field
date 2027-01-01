import Artifact.Support.FieldTheory.GeneratingTuples
import Artifact.Support.RingTheory.ArtinProductLifts

/-! # Numerical generation criteria for finite rings -/

namespace RSFBase

variable {p k s : ℕ}

/-- A degree s residue field has s distinct embeddings into the standard
field with p^s elements. -/
private theorem exists_field_embeddings (F : Type*) [Field F] [Finite F] [Fact p.Prime]
    (hcard : Nat.card F = p ^ s) (hs : 0 < s) :
    Nonempty (Fin s ↪ (F →+* GaloisField p s)) := by
  classical
  let _ := Fintype.ofFinite F
  let _ : CharP F p := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hcard)
  let _ := ZMod.algebra F p
  have hdeg : Module.finrank (ZMod p) F = s :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt
      ((FiniteField.pow_finrank_eq_natCard p F).trans hcard)
  have h : Nat.card (F →ₐ[ZMod p] GaloisField p s) = s := by
    rw [FiniteField.natCard_algHom_of_finrank_dvd, hdeg]
    rw [hdeg, GaloisField.finrank p hs.ne']
  let e := (Finite.equivFinOfCardEq h).symm
  refine ⟨⟨fun j => (e j).toRingHom, ?_⟩⟩
  intro i j hij
  exact e.injective (AlgHom.ext (fun x => DFunLike.congr_fun hij x))

variable (B : Type*) [CommRing B] [Finite B]

/-- All degree s maximal ideals contribute s distinct ring maps each.
The kernel recovers the ideal, so the contributions are pairwise disjoint. -/
theorem degree_mul_card_le_card_ringHom [Fact p.Prime] (n : MaximalSpectrum B → ℕ)
    (hcard : ∀ i, Nat.card (B ⧸ i.asIdeal) = p ^ n i) (hs : 0 < s) :
    s * Nat.card {i // n i = s} ≤ Nat.card (B →+* GaloisField p s) := by
  classical
  let _ : ∀ i : MaximalSpectrum B, Field (B ⧸ i.asIdeal) :=
    fun i => Ideal.Quotient.field i.asIdeal
  let _ : Finite (B →+* GaloisField p s) :=
    Finite.of_injective (fun f : B →+* GaloisField p s => ⇑f)
      (fun _ _ h => RingHom.ext (congrFun h))
  let T := {i // n i = s}
  let e (j : T) : Fin s ↪ ((B ⧸ j.val.asIdeal) →+* GaloisField p s) :=
    Classical.choice (exists_field_embeddings _ ((hcard j.val).trans
      (congrArg (fun t => p ^ t) j.property)) hs)
  let f : Fin s × T → (B →+* GaloisField p s) :=
    fun t => (e t.2 t.1).comp (Ideal.Quotient.mk t.2.val.asIdeal)
  have hker (t : Fin s × T) : RingHom.ker (f t) = t.2.val.asIdeal := by
    dsimp only [f]
    rw [RingHom.ker_comp_of_injective _ (e t.2 t.1).injective, Ideal.mk_ker]
  have hinj : Function.Injective f := by
    rintro ⟨a, i⟩ ⟨b, j⟩ he
    have hij : i = j := Subtype.ext (MaximalSpectrum.ext
      ((hker (a, i)).symm.trans ((congrArg RingHom.ker he).trans (hker (b, j)))))
    subst j
    have hab := (e i).injective ((RingHom.cancel_right
      (Ideal.Quotient.mk_surjective (I := i.val.asIdeal))).mp he)
    exact Prod.ext hab rfl
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective f hinj

/-- Assign generating tuples to the maximal quotients and lift them through
all local factors by the Chinese remainder theorem. -/
theorem exists_generators_of_artin_counts (hp : p.Prime) (hk : 0 < k)
    (n : MaximalSpectrum B → ℕ) (hn : ∀ i, 0 < n i)
    (hcard : ∀ i, Nat.card (B ⧸ i.asIdeal) = p ^ n i)
    (hsize : ∀ i : MaximalSpectrum B,
      Nat.card (B ⧸ i.asIdeal ^ artinExponent B) ≤ Nat.card (B ⧸ i.asIdeal) ^ 2)
    (hcount : ∀ i, n i * Nat.card {j // n j = n i} +
      ∑ j ∈ Finset.Ico 1 (n i), (p ^ j) ^ k ≤ (p ^ n i) ^ k) :
    ∃ v : Fin k → B, Algebra.adjoin ℤ (Set.range v) = ⊤ := by
  let _ : ∀ i : MaximalSpectrum B, Field (B ⧸ i.asIdeal) :=
    fun i => Ideal.Quotient.field i.asIdeal
  obtain ⟨u, hu, hsep⟩ := exists_separated_generating_tuples
    (fun i : MaximalSpectrum B => B ⧸ i.asIdeal) hp n hn hcard hcount
  obtain ⟨v, _, hv⟩ := exists_generating_lifts_artin hk hsize u hu hsep
  exact ⟨v, hv⟩

/-- It suffices to count points with values in the fields of the residue
degrees that actually occur. -/
theorem exists_generators_of_artin_ringHom_counts [Fact p.Prime] (hk : 0 < k)
    (n : MaximalSpectrum B → ℕ) (hn : ∀ i, 0 < n i)
    (hcard : ∀ i, Nat.card (B ⧸ i.asIdeal) = p ^ n i)
    (hsize : ∀ i : MaximalSpectrum B,
      Nat.card (B ⧸ i.asIdeal ^ artinExponent B) ≤ Nat.card (B ⧸ i.asIdeal) ^ 2)
    (hcount : ∀ i, Nat.card (B →+* GaloisField p (n i)) +
      ∑ j ∈ Finset.Ico 1 (n i), (p ^ j) ^ k ≤ (p ^ n i) ^ k) :
    ∃ v : Fin k → B, Algebra.adjoin ℤ (Set.range v) = ⊤ := by
  refine exists_generators_of_artin_counts B (Fact.out : p.Prime) hk n hn hcard hsize ?_
  intro i
  exact (Nat.add_le_add_right (degree_mul_card_le_card_ringHom B n hcard (hn i)) _).trans
    (hcount i)

/-- For a finite ring of prime characteristic, a uniform point count
allows the residue degrees to be chosen internally. -/
theorem exists_generators_of_all_ringHom_counts [Fact p.Prime] [CharP B p] (hk : 0 < k)
    (hsize : ∀ i : MaximalSpectrum B,
      Nat.card (B ⧸ i.asIdeal ^ artinExponent B) ≤ Nat.card (B ⧸ i.asIdeal) ^ 2)
    (hcount : ∀ s : ℕ, 0 < s → Nat.card (B →+* GaloisField p s) +
      ∑ j ∈ Finset.Ico 1 s, (p ^ j) ^ k ≤ (p ^ s) ^ k) :
    ∃ v : Fin k → B, Algebra.adjoin ℤ (Set.range v) = ⊤ := by
  classical
  have h (i : MaximalSpectrum B) : ∃ s : ℕ, 0 < s ∧ Nat.card (B ⧸ i.asIdeal) = p ^ s := by
    let _ := Ideal.Quotient.field i.asIdeal
    let _ := Fintype.ofFinite (B ⧸ i.asIdeal)
    obtain ⟨s, _, hs⟩ := FiniteField.card (B ⧸ i.asIdeal) p
    exact ⟨s, s.property, Nat.card_eq_fintype_card.trans hs⟩
  choose n hn hcard using h
  exact exists_generators_of_artin_ringHom_counts B hk n hn hcard hsize
    (fun i => hcount (n i) (hn i))

end RSFBase
