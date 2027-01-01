import Artifact.Support.Analysis.MonomialCoeff
import Artifact.Support.LinearAlgebra.RowOperator

/-! # Expansion from partitions to all ordered exponent tuples -/

noncomputable section
namespace RSFBase

open MvPolynomial Matrix Set
open scoped Matrix.Norms.L2Operator

variable {k m : ℕ}

/-- An ordered, bounded exponent vector as a monomial index. -/
def tupleExponent (k m : ℕ) : (Fin k → Fin m) ↪ (Fin k →₀ ℕ) where
  toFun d := Finsupp.equivFunOnFinite.symm (fun i => (d i).val)
  inj' := by
    intro a b hab
    exact funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective hab) i)

/-- A rectangular array containing the whole support has the same squared norm. -/
theorem coeffNormSq_eq_sum_tupleExponent (p : MvPolynomial (Fin k) ℂ)
    (hp : ∀ i, degreeOf i p < m) :
    coeffNormSq p = ∑ d : Fin k → Fin m, ‖coeff (tupleExponent k m d) p‖ ^ 2 := by
  have hs : p.support ⊆ Finset.univ.map (tupleExponent k m) := by
    intro d hd
    let a (i : Fin k) : Fin m := ⟨d i, (monomial_le_degreeOf i hd).trans_lt (hp i)⟩
    refine Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ?_⟩
    ext i
    rfl
  rw [coeffNormSq_eq_sum p hs, Finset.sum_map]

variable (h : k ≤ m)

/-- Expand a symmetric monomial into its distinct ordered exponent vectors. -/
def monomialExpansion : Matrix (Fin k → Fin m) (powersetCard (Fin m) k) ℂ :=
  Matrix.of fun d J =>
    if (fun i => (d i).val) ∈ exponentOrbit (fun i => ((tupleSubsetEquiv h).symm J i).val)
    then 1 else 0

theorem monomialExpansion_apply (d : Fin k → Fin m) (J : powersetCard (Fin m) k) :
    monomialExpansion h d J =
      if (fun i => (d i).val) ∈ exponentOrbit (fun i => ((tupleSubsetEquiv h).symm J i).val)
      then 1 else 0 := rfl

variable (u : powersetCard (Fin m) k → ℂ)

theorem monomialExpansion_mulVec (d : Fin k → Fin m) :
    (monomialExpansion h *ᵥ u) d =
      coeff (tupleExponent k m d) (monomialCombination h u) := by
  rw [coeff_monomialCombination_sum]
  simp only [mulVec, dotProduct, monomialExpansion_apply, ite_mul, one_mul, zero_mul]
  rfl

theorem sum_sq_monomialExpansion :
    (∑ d, ‖(monomialExpansion h *ᵥ u) d‖ ^ 2) = coeffNormSq (monomialCombination h u) := by
  have hp (i : Fin k) : degreeOf i (monomialCombination h u) < m := by
    have hi := i.isLt
    exact (degreeOf_monomialCombination_le h u i).trans_lt (by omega)
  rw [coeffNormSq_eq_sum_tupleExponent _ hp]
  simp only [monomialExpansion_mulVec]

theorem sum_sq_monomialExpansion_bounds :
    (∑ J, ‖u J‖ ^ 2) ≤ ∑ d, ‖(monomialExpansion h *ᵥ u) d‖ ^ 2 ∧
    (∑ d, ‖(monomialExpansion h *ᵥ u) d‖ ^ 2) ≤ (k.factorial : ℝ) * ∑ J, ‖u J‖ ^ 2 := by
  rw [sum_sq_monomialExpansion]
  exact ⟨le_coeffNormSq_monomialCombination h u, coeffNormSq_monomialCombination_le h u⟩

theorem norm_monomialExpansion_le : ‖monomialExpansion h‖ ≤ Real.sqrt k.factorial := by
  apply (l2_opNorm_le_iff_sum_sq _ (by positivity)).mpr
  rw [Real.sq_sqrt (by positivity)]
  exact fun u => (sum_sq_monomialExpansion_bounds h u).2

/-- Evaluating the ordered monomials in a column sums each distinct arrangement once. -/
theorem sum_mul_monomialExpansion (x : Fin k → ℂ) (J : powersetCard (Fin m) k) :
    ∑ d : Fin k → Fin m, (∏ i, x i ^ (d i).val) * monomialExpansion h d J =
      monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) x := by
  simp only [monomialExpansion_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    monomialSymmValue]
  refine Finset.sum_bij (fun d _ i => (d i).val) (fun _ hd => (Finset.mem_filter.mp hd).2)
    (fun _ _ _ _ he => funext fun i => Fin.ext (congrFun he i)) ?_ (fun _ _ => rfl)
  intro b hb
  have hlt (i : Fin k) : b i < m := by
    obtain ⟨σ, hσ⟩ := mem_exponentOrbit.mp hb
    rw [hσ, Function.comp_apply]
    have hi := i.isLt
    have hu := ((tupleSubsetEquiv h).symm J (σ i)).isLt
    omega
  exact ⟨fun i => ⟨b i, hlt i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩

end RSFBase
