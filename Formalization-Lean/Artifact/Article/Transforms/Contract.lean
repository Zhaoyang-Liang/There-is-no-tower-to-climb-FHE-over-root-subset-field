import Artifact.Article.Arithmetic.IntegralArithmetic
import Artifact.Support.Polynomial.ContractTriple
import Artifact.Support.LinearAlgebra.AdditiveCompoundAction

/-! # U09. Schur coordinates recovered from a two-variable convolution -/

noncomputable section
namespace RSF
open RSFBase Matrix Module Set

variable {m : ℕ} {R β ι : Type*} [CommRing R] [Fintype β] [Fintype ι]
    {h : 3 ≤ m} {B S : Basis (powersetCard (Fin m) 3) ℤ R}

/-- The coordinate indexed by an increasing triple (u,v,w) is the
rectangular exponent tuple (u,v−1,w−2). -/
theorem contractTriple_index (h : 3 ≤ m) (J : powersetCard (Fin m) 3) :
    let x := frequencyTuple J
    (fun i => ((tupleSubsetEquiv h).symm J i).val) =
      ![(x 0).val, (x 1).val - 1, (x 2).val - 2] := by
  intro x
  have he (i : Fin 3) : (x i).val = ((tupleSubsetEquiv h).symm J i).val + i.val := by
    rw [← tupleSubsetEquiv_column h, Equiv.apply_symm_apply]
    rfl
  funext i
  fin_cases i <;> simp [he]

/-- The same precomputed array works for all inputs d. The matrix index b
may be the pair of exponents (a,b) and r the digit index. -/
theorem BasisArithmetic.contract_coeff (hb : BasisArithmetic h B S)
    (L : β → Matrix (Fin m) (Fin m) ℤ) (K : β → ι → R) (d : ι → R)
    (J : powersetCard (Fin m) 3) :
    let H := contractTriple (intTrinomial m) h L (fun b r => B.equivFun (K b r))
      (fun r => S.equivFun (d r))
    let x := frequencyTuple J
    S.repr (∑ b, ∑ r, K b r * additiveCompoundMap S (L b) (d r)) J =
      H ![x 0,x 1,x 2] - H ![x 1,x 0,x 2] + H ![x 2,x 0,x 1] := by
  intro H x
  have hx : ![x 0,x 1,x 2] = frequencyTuple J := by
    funext i
    fin_cases i <;> rfl
  refine Eq.trans ?_ (contractTriple_coeff (intTrinomial m) h L (fun b r => B.equivFun (K b r))
    (fun r => S.equivFun (d r)) (x 0) (x 1) (x 2))
  rw [hx, Finset.sum_comm]
  simp only [map_sum, Finsupp.finsetSum_apply, gridCoeffs, gridReduce_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
  have he : S.equivFun (additiveCompoundMap S (L b) (d r)) =
      (additiveCompound 3 (L b)) *ᵥ S.equivFun (d r) :=
    Matrix.repr_toLin S S _ _
  have hp := hb.read_product (additiveCompoundMap S (L b) (d r)) (K b r) J
  rw [he, mul_comm _ (K b r)] at hp
  exact hp.symm

end RSF
