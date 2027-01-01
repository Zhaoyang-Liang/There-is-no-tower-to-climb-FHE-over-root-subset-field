import Artifact.Support.LinearAlgebra.SchurPermutation
import Artifact.Article.Bases.IntegralEvaluation
import Artifact.Support.Analysis.MonomialCoeff
import Artifact.Support.Analysis.AlternantCoeff
import Artifact.Support.LinearAlgebra.VandermondeDegree
import Artifact.Support.Polynomial.GridEvaluation

/-! # From an evaluation identity to a polynomial change of coordinates -/

namespace RSF
open RSFBase Set Matrix MvPolynomial
variable {k m : ℕ}

private theorem alternant_eq_vandermonde_mul_schur (a : RectTuple k m) (x : Fin k → ℂ) :
    alternant (fun i => (a i).val + i.val) x = (vandermonde x).det * schurValue a x := by
  by_cases h : Function.Injective x
  · rw [schurValue, mul_div_cancel₀ _ (det_vandermonde_ne_zero_iff.mpr h)]
    rfl
  · have hd := Function.not_injective_iff.mp h
    rw [det_vandermonde_eq_zero_iff.mpr hd, zero_mul]
    obtain ⟨i, j, he, hn⟩ := hd
    apply Matrix.det_zero_of_row_eq hn
    funext r
    simp only [Matrix.of_apply, he]

/-- Multiplying the monomial expansion by the Vandermonde determinant
converts it to an alternant expansion. Values on a single grid suffice,
including when the change of basis was obtained from an integral order. -/
theorem changeBasis_polynomial (h : k ≤ m) {v : Fin m → ℂ}
    (hv : Function.Injective v)
    (R : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℂ)
    (hR : monomialMatrix h v = schurMatrix h v * R)
    (u : powersetCard (Fin m) k → ℂ) :
    (vandermonde (X : Fin k → MvPolynomial (Fin k) ℂ)).det * monomialCombination h u =
      alternantCombination h (R *ᵥ u) := by
  refine eq_of_eval_grid hv ?_ (degreeOf_alternantCombination_lt h _) ?_
  · intro i
    have hd := degreeOf_vandermonde_prod_mul_le h _ (degreeOf_monomialCombination_le h u)
      (Finset.Subset.refl (vandermondePairs k)) i
    rw [prod_vandermondePairs] at hd
    exact hd.trans_lt (Nat.sub_lt (lt_of_lt_of_le (Fin.pos i) h) (by decide))
  intro f
  let x := v ∘ f
  have hm : (vandermonde (X : Fin k → MvPolynomial (Fin k) ℂ)).map (eval x) =
      vandermonde x := by
    ext i j
    simp only [Matrix.map_apply, vandermonde_apply, map_pow, eval_X]
  change eval x _ = eval x _
  rw [map_mul, RingHom.map_det, RingHom.mapMatrix_apply, hm, ← aeval_eq_eval,
    aeval_monomialCombination, aeval_alternantCombination]
  simp_rw [alternant_eq_vandermonde_mul_schur, mul_left_comm _ (vandermonde x).det _]
  rw [← Finset.mul_sum]
  by_cases hf : Function.Injective f
  · let σ := Tuple.sort f
    let e := OrderEmbedding.ofStrictMono (f ∘ σ)
      ((Tuple.monotone_sort f).strictMono_of_injective (hf.comp σ.injective))
    let T := powersetCard.ofFinEmbEquiv e
    have ht : selectedValues v T = x ∘ σ := by
      rw [selectedValues, show T = powersetCard.ofFinEmbEquiv e from rfl, Equiv.symm_apply_apply]
      rfl
    have he := congrFun (congrArg (fun A => A *ᵥ u) hR) T
    rw [← mulVec_mulVec, mulVec_apply, mulVec_apply, dotProduct, dotProduct] at he
    simp only [row_apply, monomialMatrix, schurMatrix, of_apply, ht, monomialSymmValue_comp,
      schurValue_comp] at he
    congr 1
    simpa only [mul_comm] using he
  · have hz : (vandermonde x).det = 0 := by
      apply not_ne_iff.mp
      exact fun hd => hf ((det_vandermonde_ne_zero_iff.mp hd).of_comp)
    rw [hz, zero_mul, zero_mul]

end RSF
