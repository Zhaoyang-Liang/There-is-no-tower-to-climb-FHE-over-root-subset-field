import Artifact.Article.Certificates.RowNodes
import Artifact.Article.Certificates.RowEntry
import Artifact.Article.Certificates.RowDet
import Artifact.Article.Bases.SchurTriples

/-! # From integer certificates to the operator norm of every real Schur row -/

namespace RSF.RowCheck
open RSFBase.GaussianBounds Matrix
open scoped ComplexConjugate

/-- The integer tests need only certify one numbering of the approximate nodes.
The conclusion applies to any ordering of the actual roots. -/
theorem schur_real_certificate {m : ℕ} (hm : 3 ≤ m) (hM : m ≤ 74) (z : ℕ → GaussianInt)
    (hn : ∀ i < m, nodeOK m (z i))
    (hs : ∀ i j, i < j → j < m → apart (z i) (z j))
    (he : ∀ i < m, ∀ j < m, entryOK (z i) (z j) ∧ entryOK (z i) (star (z j)))
    (hd : ∀ i j k, i < j → j < k → k < m →
      detOK (det3 (fun u v => gram (z u) (z v)) i j k)
        (det3 (fun u v => gram (z u) (star (z v))) i j k))
    {v : Fin m → ℂ} (hv : Function.Injective v) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (T : Set.powersetCard (Fin m) 3) :
    let s := schurMatrix hm v T
    ‖RSFBase.realRowOperator s‖ < 102 / 125 * Real.sqrt (∑ U, ‖s U‖ ^ 2) := by
  obtain ⟨e, h⟩ := nodes_close (by omega) hM (fun i => z i)
    (fun i => hn i i.isLt) (fun i j hij => hs i j hij j.isLt)
  refine schur_real_bound_of_ordered hm e ?_ hv hr T
  intro u hu W
  refine det_bound (fun i j => gram (z i) (z j)) (fun i j => gram (z i) (star (z j)))
    (fun i => (u i).val) (hd _ _ _ (hu (by decide : (0 : Fin 3) < 1))
      (hu (by decide : (1 : Fin 3) < 2)) (u 2).isLt) ?_ ?_
  · intro i j
    simp only [W, Matrix.mul_apply, transpose_apply, submatrix_apply, vandermonde_apply, id_eq]
    exact entry_close (he _ (u i).isLt _ (u j).isLt).1
      (complexRoot_equation (e (u i))) (complexRoot_equation (e (u j)))
      (h (u i)).1 (h (u j)).1 (h (u i)).2 (h (u j)).2
  · intro i j
    simp only [W, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, vandermonde_apply,
      id_eq, Complex.star_def, map_pow]
    refine entry_close (he _ (u i).isLt _ (u j).isLt).2
      (complexRoot_equation (e (u i))) (root_equation_conj (complexRoot_equation (e (u j))))
      (h (u i)).1 ?_ (h (u i)).2 ?_
    · rw [scaled_star, ← map_sub, Complex.norm_conj]
      exact (h (u j)).1
    · rw [scaled_star, Complex.norm_conj]
      exact (h (u j)).2

end RSF.RowCheck
