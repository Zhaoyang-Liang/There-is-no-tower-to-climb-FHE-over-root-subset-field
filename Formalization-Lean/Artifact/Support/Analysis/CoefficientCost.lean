import Artifact.Support.Analysis.AlternantCoeff
import Artifact.Support.Analysis.MonomialCoeff
import Artifact.Support.LinearAlgebra.DifferenceCost

/-! # Cost of expanding and extracting symmetric and alternating coefficients

Each exponent vector selects a coordinate independently of the input. Signs in
the alternating case can be handled once per input by retaining its negative.
-/

namespace RSFBase

open MvPolynomial

variable {T : Type*} {k m : ℕ} (h : k ≤ m)
    (u : T → Set.powersetCard (Fin m) k → ℂ)

/-- Monomial symmetric expansion only copies entries and supplies zeros. -/
theorem coeffArray_monomial_cost :
    AddCost 0 (fun J x => u x J) (coeffArray m (fun x => monomialCombination h (u x))) := by
  apply AddCost.copy
  intro d
  let D := Finsupp.equivFunOnFinite.symm fun i => (d i).val
  by_cases hd : ∃ J, (D : Fin k → ℕ) ∈ exponentOrbit (fun i => ((tupleSubsetEquiv h).symm J i).val)
  · obtain ⟨J, hJ⟩ := hd
    exact Or.inr ⟨J, funext fun x => coeff_monomialCombination h (u x) J hJ⟩
  · left
    funext x
    change coeff D (monomialCombination h (u x)) = 0
    apply notMem_support_iff.mp
    intro hs
    obtain ⟨J, _, hJ⟩ := (mem_support_monomialCombination_iff h (u x) D).mp hs
    exact hd ⟨J, hJ⟩

/-- The weakly increasing exponent vector of each tuple lies in the box. -/
theorem coeffArray_monomial_inverse_cost :
    AddCost 0 (coeffArray m (fun x => monomialCombination h (u x))) (fun J x => u x J) := by
  apply AddCost.copy
  intro J
  let a := (tupleSubsetEquiv h).symm J
  let d : Fin k → Fin m := fun i => ⟨(a i).val, by
    have := (a i).isLt
    have hk := Fin.pos i
    omega⟩
  refine Or.inr ⟨d, funext fun x => ?_⟩
  exact (coeff_monomialCombination h (u x) J
    (d := Finsupp.equivFunOnFinite.symm fun i => (d i).val) (self_mem_exponentOrbit _)).symm

/-- A single negative copy of each input suffices for every permuted term. -/
theorem coeffArray_alternant_cost_choose :
    AddCost (m.choose k) (fun J x => u x J)
      (coeffArray m (fun x => alternantCombination h (u x))) := by
  have hc : Nat.card (Set.powersetCard (Fin m) k) = m.choose k := by
    rw [Set.powersetCard.card, Nat.card_fin]
  rw [← hc]
  apply AddCost.signed_copy_of_inputs
  intro d
  let D := Finsupp.equivFunOnFinite.symm fun i => (d i).val
  by_cases hd : ∃ J : Set.powersetCard (Fin m) k, ∃ σ, alternantExponent J σ = D
  · obtain ⟨J, σ, hD⟩ := hd
    have he (x : T) : coeffArray m (fun t => alternantCombination h (u t)) d x =
        (Equiv.Perm.sign σ : ℤ) • u x J := by
      change coeff D (alternantCombination h (u x)) = _
      rw [← hD, coeff_alternantCombination]
    refine Or.inr ⟨J, ?_⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · exact Or.inl (funext fun x => by simp [he, hs])
    · exact Or.inr (funext fun x => by simp [he, hs])
  · push Not at hd
    exact Or.inl (funext fun x => coeff_alternantCombination_eq_zero h (u x) D hd)

/-- The uniform cost bound in terms of the number of entries in the entire box. -/
theorem coeffArray_alternant_cost :
    AddCost (m ^ k) (fun J x => u x J) (coeffArray m (fun x => alternantCombination h (u x))) :=
  (coeffArray_alternant_cost_choose h u).weaken (Nat.choose_le_pow m k)

/-- The sorted exponent vector has positive sign, so extraction is free. -/
theorem coeffArray_alternant_inverse_cost :
    AddCost 0 (coeffArray m (fun x => alternantCombination h (u x))) (fun J x => u x J) := by
  apply AddCost.copy
  intro J
  exact Or.inr ⟨Set.powersetCard.ofFinEmbEquiv.symm J,
    funext fun x => (coeff_alternantCombination_sorted h (u x) J).symm⟩

end RSFBase
