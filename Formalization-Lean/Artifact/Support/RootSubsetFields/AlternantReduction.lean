import Mathlib.Data.ZMod.Basic
import Artifact.Support.Polynomial.IntegerGrid
import Artifact.Support.Polynomial.GridReduce
import Artifact.Support.RootSubsetFields.AlternantEvaluation

/-! # Recovering the integral alternant from distinct and repeated tuples -/

namespace RSFBase
open Matrix MvPolynomial

variable {ι L : Type*} [Fintype ι] [Field L] [CharZero L] {k m : ℕ}

omit [Fintype ι] in
/-- Every injective tuple comes from an ordering of the corresponding subset. -/
theorem exists_ordered_subset {t : Fin k → ι} (ht : Function.Injective t) :
    ∃ (U : Set.powersetCard ι k) (s : Fin k ≃ ↑U.val), ∀ i, (s i).val = t i := by
  let U : Set.powersetCard ι k := ⟨Finset.univ.map ⟨t, ht⟩, by
    rw [Set.powersetCard.mem_iff, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
  let u (i : Fin k) : U.val := ⟨t i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hu : Function.Bijective u := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_coe, Fintype.card_fin]
    exact ⟨fun _ _ h => ht (congrArg Subtype.val h), U.property.symm⟩
  exact ⟨U, Equiv.ofBijective u hu, fun _ => rfl⟩

/-- Values on distinct tuples and vanishing at repeated ones determine all
integral coefficients, including signs. -/
theorem gridReduce_eq_alternant_of_orderings {f : Polynomial ℤ} (hf : f.Monic)
    (hd : f.natDegree = m) (hm : 0 < m) {β : ι → L}
    (hinj : Function.Injective β) (hc : Fintype.card ι = m)
    (hβ : ∀ i, Polynomial.aeval (β i) f = 0) (h : k ≤ m)
    (P : MvPolynomial (Fin k) ℤ) (u : Set.powersetCard (Fin m) k → ℤ)
    (hrep : ∀ t : Fin k → ι, ¬ Function.Injective t → aeval (β ∘ t) P = 0)
    (hord : ∀ (U : Set.powersetCard ι k) (t : Fin k ≃ ↑U.val),
      aeval (fun i => β (t i)) P = aeval (fun i => β (t i)) (alternantCombination h u)) :
    gridReduce f P = alternantCombination h u := by
  let v : Fin m ≃ ι := Fintype.equivOfCardEq ((Fintype.card_fin m).trans hc.symm)
  refine eq_of_aeval_grid (hinj.comp v.injective) ?_ (degreeOf_alternantCombination_lt h u) ?_
  · intro i
    exact (degreeOf_gridReduce hf (hd.symm ▸ hm) P i).trans_eq hd
  · intro x
    let t := v ∘ x
    change aeval (β ∘ t) (gridReduce f P) = aeval (β ∘ t) _
    rw [aeval_gridReduce hf P (β ∘ t) (fun i => hβ (t i))]
    by_cases ht : Function.Injective t
    · obtain ⟨U, s, hs⟩ := exists_ordered_subset ht
      simpa only [hs, Function.comp_def] using hord U s
    · have hz : (vandermonde (β ∘ t)).det = 0 := by
        obtain ⟨r, s, he, hne⟩ := Function.not_injective_iff.mp ht
        exact det_vandermonde_eq_zero_iff.mpr ⟨r, s, congrArg β he, hne⟩
      rw [hrep t ht, aeval_alternantCombination_int, hz, zero_mul]

end RSFBase

namespace RSFBase
open MvPolynomial

/-- Integral recovery at sorted exponents and its compatibility with every
coefficient map, including reduction modulo a nonprime modulus. -/
theorem sorted_coeff_of_eq_alternant {k m : ℕ} {h : k ≤ m} {P : MvPolynomial (Fin k) ℤ}
    {u : Set.powersetCard (Fin m) k → ℤ} (he : P = alternantCombination h u)
    (J : Set.powersetCard (Fin m) k) :
    P.coeff (alternantExponent J 1) = u J ∧
      ∀ (n : ℕ), (map (Int.castRingHom (ZMod n)) P).coeff (alternantExponent J 1) =
        (u J : ZMod n) := by
  have hs : P.coeff (alternantExponent J 1) = u J :=
    he.symm ▸ coeff_alternantCombination_sorted h u J
  refine ⟨hs, fun n => ?_⟩
  rw [coeff_map, hs]
  rfl

end RSFBase
