import Artifact.Support.Polynomial.ContractPass
import Artifact.Support.LinearAlgebra.AxisContractSign

/-! # Recovering three alternating coefficients from one two-variable convolution -/

noncomputable section
namespace RSFBase
open Matrix Set
open scoped Polynomial

variable {m : ℕ} {B ι : Type*} [Fintype B] [Fintype ι]

private theorem triple_eta (x : Fin 3 → Fin m) : ![x 0, x 1, x 2] = x := by
  funext i
  fin_cases i <;> rfl

private def cyclicThird : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem cyclicThird_apply (u v w : Fin m) :
    ![u,v,w] ∘ cyclicThird = ![w,u,v] := by
  funext i
  fin_cases i <;> rfl

private theorem swapFirst_apply (u v w : Fin m) :
    ![u,v,w] ∘ Equiv.swap (0 : Fin 3) 1 = ![v,u,w] := by
  funext i
  fin_cases i <;> rfl

theorem contractFirst_signed (L : Matrix (Fin m) (Fin m) ℤ)
    (d : powersetCard (Fin m) 3 → ℤ) (u v w : Fin m) :
    contractFirst L (signedFrequencyExtension d) ![u,v,w] = contractAxis L d u v w := by
  rw [contractFirst, contractAxis]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : (Fin.cons l (Fin.tail ![u,v,w]) : Fin 3 → Fin m) = ![l,v,w] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  rfl

/-- Acting on the three variables corresponds to two signed permutations
of the first-axis output in addition to that output itself. -/
private theorem signed_contract_three (L : Matrix (Fin m) (Fin m) ℤ)
    (d : powersetCard (Fin m) 3 → ℤ) :
    let A := contractFirst L (signedFrequencyExtension d)
    signedFrequencyExtension ((additiveCompound 3 L) *ᵥ d) =
      A + (-(fun x => A (x ∘ Equiv.swap (0 : Fin 3) 1))) + (fun x => A (x ∘ cyclicThird)) := by
  intro A
  funext x
  rw [← triple_eta x]
  simp only [Pi.add_apply, Pi.neg_apply,
    signedFrequencyExtension_additiveCompound_three, A, contractFirst_signed]
  rw [contractAxis_swap L d (x 1) (x 0) (x 2), swapFirst_apply (x 0) (x 1) (x 2),
    cyclicThird_apply (x 0) (x 1) (x 2), contractFirst_signed, contractFirst_signed]

/-- A symmetric key commutes with permuting the three indices. -/
theorem boxConvolution_contract_three (f : ℤ[X]) (L : Matrix (Fin m) (Fin m) ℤ)
    (d : powersetCard (Fin m) 3 → ℤ) (K : (Fin 3 → Fin m) → ℤ)
    (hK : ∀ x (σ : Equiv.Perm (Fin 3)), K (x ∘ σ) = K x) (u v w : Fin m) :
    let H := boxConvolution f (contractFirst L (signedFrequencyExtension d)) K
    boxConvolution f (signedFrequencyExtension ((additiveCompound 3 L) *ᵥ d)) K ![u,v,w] =
      H ![u,v,w] - H ![v,u,w] + H ![w,u,v] := by
  intro H
  rw [signed_contract_three, boxConvolution_add_left, boxConvolution_add_left,
    boxConvolution_neg_left, ← boxConvolution_perm f _ K ![u,v,w]
      (Equiv.swap (0 : Fin 3) 1) (fun x => hK x _),
    ← boxConvolution_perm f _ K ![u,v,w] cyclicThird (fun x => hK x _),
    swapFirst_apply, cyclicThird_apply, sub_eq_add_neg]

/-- The array H of the two-variable method, using symmetric keys and
the signed extensions of the input Schur coordinate vectors. -/
def contractTriple (f : ℤ[X]) (h : 3 ≤ m) (L : B → Matrix (Fin m) (Fin m) ℤ)
    (K : B → ι → powersetCard (Fin m) 3 → ℤ)
    (d : ι → powersetCard (Fin m) 3 → ℤ) : (Fin 3 → Fin m) → ℤ :=
  contractOnline f (contractOffline f L (fun b r => gridCoeffs m (monomialCombination h (K b r))))
    (fun r => signedFrequencyExtension (d r))

/-- Reading three entries of H recovers every coefficient of the direct
three-variable product, including the repeated-index zeros. -/
theorem contractTriple_coeff (f : ℤ[X]) (h : 3 ≤ m) (L : B → Matrix (Fin m) (Fin m) ℤ)
    (K : B → ι → powersetCard (Fin m) 3 → ℤ)
    (d : ι → powersetCard (Fin m) 3 → ℤ) (u v w : Fin m) :
    let H := contractTriple f h L K d
    gridCoeffs m (gridReduce f (∑ r, ∑ b, alternantCombination h
      ((additiveCompound 3 (L b)) *ᵥ d r) * monomialCombination h (K b r))) ![u,v,w] =
      H ![u,v,w] - H ![v,u,w] + H ![w,u,v] := by
  intro H
  simp only [H, contractTriple, contractOnline_eq, gridReduce_sum, gridCoeffs_sum, Finset.sum_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
  have ha := degreeOf_alternantCombination_lt h ((additiveCompound 3 (L b)) *ᵥ d r)
  have hb : ∀ i, MvPolynomial.degreeOf i (monomialCombination h (K b r)) < m :=
    fun i => (degreeOf_monomialCombination_le h (K b r) i).trans_lt (by omega)
  rw [gridCoeffs_gridReduce_mul f _ _ ha hb,
    show gridCoeffs m (alternantCombination h ((additiveCompound 3 (L b)) *ᵥ d r)) =
      signedFrequencyExtension ((additiveCompound 3 (L b)) *ᵥ d r) from
        funext (gridCoeffs_alternantCombination h _)]
  exact boxConvolution_contract_three f (L b) (d r) _ (gridCoeffs_monomialCombination_perm h _)
    u v w

end RSFBase
