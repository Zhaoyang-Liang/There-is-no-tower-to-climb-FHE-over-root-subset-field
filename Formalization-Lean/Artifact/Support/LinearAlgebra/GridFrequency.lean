import Artifact.Support.LinearAlgebra.GridNTTProduct
import Mathlib.Tactic.FinCases

/-! # Symmetric and alternating coefficient arrays on a finite grid -/

namespace RSFBase
open Set MvPolynomial

variable {m k : ℕ} {R : Type*}

/-- Sorting an injective tuple gives its increasing representative and permutation. -/
theorem exists_frequencyTuple_perm (ν : Fin k → Fin m) (hν : Function.Injective ν) :
    ∃ (J : powersetCard (Fin m) k) (σ : Equiv.Perm (Fin k)), ν = frequencyTuple J ∘ σ := by
  let e := OrderEmbedding.ofStrictMono (ν ∘ Tuple.sort ν)
    ((Tuple.monotone_sort ν).strictMono_of_injective (hν.comp (Tuple.sort ν).injective))
  refine ⟨powersetCard.ofFinEmbEquiv e, (Tuple.sort ν).symm, ?_⟩
  rw [frequencyTuple, Equiv.symm_apply_apply]
  change ν = (ν ∘ Tuple.sort ν) ∘ (Tuple.sort ν).symm
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

section Signed

variable [AddCommGroup R]

/-- The signed extension is alternating on every tuple, including repetitions. -/
theorem signedFrequencyExtension_comp_perm (d : powersetCard (Fin m) k → R)
    (ν : Fin k → Fin m) (σ : Equiv.Perm (Fin k)) :
    signedFrequencyExtension d (ν ∘ σ) =
      (Equiv.Perm.sign σ : ℤ) • signedFrequencyExtension d ν := by
  by_cases hν : Function.Injective ν
  · obtain ⟨J, τ, rfl⟩ := exists_frequencyTuple_perm ν hν
    rw [show (frequencyTuple J ∘ τ) ∘ σ = frequencyTuple J ∘ (τ * σ) from rfl,
      signedFrequencyExtension_perm, signedFrequencyExtension_perm,
      map_mul, Units.val_mul, mul_comm, mul_smul]
  · have h : ¬ Function.Injective (ν ∘ σ) := by
      intro he
      apply hν
      simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
        he.comp σ.symm.injective
    rw [signedFrequencyExtension_repeated _ _ h, signedFrequencyExtension_repeated _ _ hν, smul_zero]

/-- Swapping the last two indices of a triple negates its coefficient. -/
theorem signedFrequencyExtension_swap_last (d : powersetCard (Fin m) 3 → R) (u v w : Fin m) :
    signedFrequencyExtension d ![u,w,v] = -signedFrequencyExtension d ![u,v,w] := by
  have he : ![u,w,v] = ![u,v,w] ∘ Equiv.swap (1 : Fin 3) 2 := by
    funext i
    fin_cases i <;> rfl
  rw [he, signedFrequencyExtension_comp_perm, Equiv.Perm.sign_swap (by decide)]
  simp

end Signed

variable [CommRing R]

/-- The coefficient on every grid tuple is the signed extension of the sorted data. -/
theorem gridCoeffs_alternantCombination (h : k ≤ m) (d : powersetCard (Fin m) k → R)
    (ν : Fin k → Fin m) :
    gridCoeffs m (alternantCombination h d) ν = signedFrequencyExtension d ν := by
  rw [gridCoeffs]
  by_cases hν : Function.Injective ν
  · obtain ⟨J, σ, rfl⟩ := exists_frequencyTuple_perm ν hν
    rw [signedFrequencyExtension_perm]
    exact coeff_alternantCombination h d J σ
  · rw [signedFrequencyExtension_repeated _ _ hν]
    apply coeff_alternantCombination_eq_zero
    intro J σ he
    have he' : frequencyTuple J ∘ σ = ν := (tupleExponent k m).injective he
    exact hν (he' ▸ (frequencyTuple_strictMono J).injective.comp σ.injective)

/-- Permuting any bounded exponent tuple preserves a symmetric coefficient. -/
theorem gridCoeffs_isSymmetric_perm {P : MvPolynomial (Fin k) R} (hP : P.IsSymmetric)
    (ν : Fin k → Fin m) (σ : Equiv.Perm (Fin k)) :
    gridCoeffs m P (ν ∘ σ) = gridCoeffs m P ν := by
  exact coeff_eq_of_mem_exponentOrbit hP (d := tupleExponent k m (ν ∘ σ))
    (a := fun i => (ν i).val) (mem_exponentOrbit.mpr ⟨σ, rfl⟩)

theorem gridCoeffs_monomialCombination_perm (h : k ≤ m) (u : powersetCard (Fin m) k → R)
    (ν : Fin k → Fin m) (σ : Equiv.Perm (Fin k)) :
    gridCoeffs m (monomialCombination h u) (ν ∘ σ) =
      gridCoeffs m (monomialCombination h u) ν :=
  gridCoeffs_isSymmetric_perm (monomialCombination_isSymmetric h u) ν σ

end RSFBase
