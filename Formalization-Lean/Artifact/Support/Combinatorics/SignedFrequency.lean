import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Hom.PowersetCard
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators

/-! # Signed extension from increasing frequency tuples -/

noncomputable section
namespace RSFBase
open Set

variable {k n : ℕ} {R : Type*}

/-- The representative of a frequency set is its strictly increasing enumeration. -/
def frequencyTuple (J : powersetCard (Fin n) k) : Fin k → Fin n :=
  powersetCard.ofFinEmbEquiv.symm J

theorem frequencyTuple_strictMono (J : powersetCard (Fin n) k) :
    StrictMono (frequencyTuple J) := (powersetCard.ofFinEmbEquiv.symm J).strictMono

theorem frequencyTuple_injective :
    Function.Injective (frequencyTuple (k := k) (n := n)) := by
  intro J L h
  apply powersetCard.ofFinEmbEquiv.symm.injective
  ext i : 1
  exact congrFun h i

/-- Exactly one multiplication per increasing tuple, with no repeated tuples. -/
def compressedProducts [Mul R] (A B : (Fin k → Fin n) → R)
    (J : powersetCard (Fin n) k) : R :=
  A (frequencyTuple J) * B (frequencyTuple J)

theorem compressedProducts_count (n k : ℕ) :
    Nat.card (powersetCard (Fin n) k) = n.choose k := by
  rw [powersetCard.card, Nat.card_fin]

private def sortedFrequency (ν : Fin k → Fin n) (hν : Function.Injective ν) :
    powersetCard (Fin n) k :=
  powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono (ν ∘ Tuple.sort ν)
    ((Tuple.monotone_sort ν).strictMono_of_injective (hν.comp (Tuple.sort ν).injective)))

private theorem frequencyTuple_sorted (ν : Fin k → Fin n) (hν : Function.Injective ν) :
    frequencyTuple (sortedFrequency ν hν) = ν ∘ Tuple.sort ν := by
  rw [frequencyTuple, sortedFrequency, Equiv.symm_apply_apply]
  rfl

section Extension

variable [AddCommGroup R]

/-- Restore all permutations with their determinant signs, filling repeated
indices with zero even when the coefficient ring has characteristic two. -/
def signedFrequencyExtension (u : powersetCard (Fin n) k → R) (ν : Fin k → Fin n) : R := by
  classical
  exact if h : Function.Injective ν then
    (Equiv.Perm.sign (Tuple.sort ν) : ℤ) • u (sortedFrequency ν h) else 0

theorem signedFrequencyExtension_repeated (u : powersetCard (Fin n) k → R)
    (ν : Fin k → Fin n) (h : ¬Function.Injective ν) : signedFrequencyExtension u ν = 0 := by
  simp [signedFrequencyExtension, h]

theorem signedFrequencyExtension_perm (u : powersetCard (Fin n) k → R)
    (J : powersetCard (Fin n) k) (σ : Equiv.Perm (Fin k)) :
    signedFrequencyExtension u (frequencyTuple J ∘ σ) = (Equiv.Perm.sign σ : ℤ) • u J := by
  let ν := frequencyTuple J ∘ σ
  have hν : Function.Injective ν := (frequencyTuple_strictMono J).injective.comp σ.injective
  have h : ν ∘ (σ⁻¹ : Equiv.Perm (Fin k)) = frequencyTuple J := by
    rw [show ν = frequencyTuple J ∘ σ from rfl, Function.comp_assoc, Equiv.Perm.inv_def,
      Equiv.self_comp_symm, Function.comp_id]
  have he : ν ∘ Tuple.sort ν = ν ∘ (σ⁻¹ : Equiv.Perm (Fin k)) :=
    Tuple.unique_monotone (Tuple.monotone_sort ν) (by rw [h]; exact (frequencyTuple_strictMono J).monotone)
  have hs : Tuple.sort ν = σ⁻¹ := Equiv.ext fun i => hν (congrFun he i)
  have hJ : sortedFrequency ν hν = J :=
    frequencyTuple_injective ((frequencyTuple_sorted ν hν).trans (he.trans h))
  change signedFrequencyExtension u ν = _
  simp only [signedFrequencyExtension, dite_eq_left hν, hs, hJ, Equiv.Perm.sign_inv]

theorem signedFrequencyExtension_sum {ι : Type*} [Fintype ι]
    (u : ι → powersetCard (Fin n) k → R) :
    signedFrequencyExtension (∑ i, u i) = ∑ i, signedFrequencyExtension (u i) := by
  funext ν
  by_cases h : Function.Injective ν
  · simp [signedFrequencyExtension, h, Finset.sum_apply, Finset.smul_sum]
  · simp [signedFrequencyExtension, h, Finset.sum_apply]

end Extension

/-- Only the alternating input needs to vanish at repeated frequencies. -/
theorem signedFrequencyExtension_compressedProducts [CommRing R]
    (A B : (Fin k → Fin n) → R)
    (hA : ∀ ν (σ : Equiv.Perm (Fin k)), A (ν ∘ σ) = (Equiv.Perm.sign σ : ℤ) • A ν)
    (hz : ∀ ν, ¬ Function.Injective ν → A ν = 0)
    (hB : ∀ ν (σ : Equiv.Perm (Fin k)), B (ν ∘ σ) = B ν) :
    signedFrequencyExtension (compressedProducts A B) = A * B := by
  funext ν
  by_cases h : Function.Injective ν
  · let J := sortedFrequency ν h
    have he : frequencyTuple J ∘ ((Tuple.sort ν)⁻¹ : Equiv.Perm (Fin k)) = ν := by
      rw [show J = sortedFrequency ν h from rfl, frequencyTuple_sorted,
        Function.comp_assoc, Equiv.Perm.inv_def, Equiv.self_comp_symm, Function.comp_id]
    rw [← he, signedFrequencyExtension_perm, Pi.mul_apply, hA, hB,
      compressedProducts, smul_mul_assoc]
  · rw [signedFrequencyExtension_repeated _ _ h, Pi.mul_apply, hz ν h, zero_mul]

end RSFBase
