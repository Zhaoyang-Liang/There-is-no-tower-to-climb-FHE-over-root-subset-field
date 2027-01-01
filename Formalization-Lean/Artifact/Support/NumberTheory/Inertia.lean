import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.RingTheory.Polynomial.Morse

/-! # Generation by the finite inertia subgroups over ℚ

If an intermediate field is fixed by every inertia subgroup, multiplicativity
of ramification indices forces all its finite primes to be unramified.
Minkowski's theorem then forces the intermediate field to be ℚ.
-/

namespace RSFBase
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

/-- If the subgroup fixing an intermediate field contains the inertia at P,
the prime under P is unramified over the integers. -/
theorem unramified_of_inertia_le (H : Subgroup Gal(K/ℚ))
    (E : IntermediateField ℚ K) [IsGaloisGroup H E K]
    (p : Ideal (𝓞 E)) [p.IsMaximal] (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver p]
    (hle : P.inertia Gal(K/ℚ) ≤ H) : Algebra.IsUnramifiedAt ℤ p := by
  have _ : IsGaloisGroup H (𝓞 E) (𝓞 K) := .of_isFractionRing H _ _ E K
  have _ : Finite (𝓞 E ⧸ p) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.IsMaximal.ne_bot_of_isIntegral_int p)
  have hcard : Nat.card (P.inertia H) = Nat.card (P.inertia Gal(K/ℚ)) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  rw [Ideal.card_inertia_eq_ramificationIdxIn p,
    Ideal.ramificationIdxIn_eq_ramificationIdx p P H,
    Ideal.card_inertia_eq_ramificationIdxIn (P.under ℤ),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(K/ℚ),
    Ideal.ramificationIdx_tower p P (R := ℤ)] at hcard
  apply Ideal.ramificationIdx_eq_one_iff.mp
  exact Nat.eq_of_mul_eq_mul_right (P.ramificationIdx_pos (𝓞 E))
    (hcard.symm.trans (one_mul _).symm)

/-- The automorphism group of a finite Galois extension of ℚ is generated
by the inertia subgroups at the maximal ideals of its ring of integers. -/
theorem iSup_inertia_eq_top (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    (⨆ m : MaximalSpectrum (𝓞 K), m.asIdeal.inertia Gal(K/ℚ)) = ⊤ := by
  let H := ⨆ m : MaximalSpectrum (𝓞 K), m.asIdeal.inertia Gal(K/ℚ)
  let E := IntermediateField.fixedField H
  have _ : IsGaloisGroup H E K := IsGaloisGroup.subgroup Gal(K/ℚ) ℚ K H
  have hdeg : Module.finrank ℚ E = 1 := by
    by_contra h
    obtain ⟨p, _, hp⟩ := NumberField.exists_not_isUnramifiedAt_int (𝒪 := 𝓞 E) h
    obtain ⟨P, hP, _⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p
    exact hp (unramified_of_inertia_le H E p P
      (le_iSup (fun m : MaximalSpectrum (𝓞 K) => m.asIdeal.inertia Gal(K/ℚ)) ⟨P, hP⟩))
  apply H.eq_top_of_card_eq
  rw [IsGaloisGroup.card_eq_finrank H E K, IsGalois.card_aut_eq_finrank,
    ← Module.finrank_mul_finrank ℚ E K, hdeg, one_mul]

end RSFBase
