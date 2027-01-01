import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-! # Pairwise distance bounds for the Vandermonde determinant -/

namespace RSFBase
open Matrix Finset

variable {k : ℕ} {F : Type*} [NormedField F]

private theorem prod_over_pairs_const (k : ℕ) (c : ℝ) :
    (∏ i : Fin k, ∏ _j ∈ Ioi i, c) = c ^ k.choose 2 := by
  have hcard (i : Fin k) : #(Ioi i) = (Fin.revPerm i).val := by
    change #(Ioi i) = i.rev.val
    rw [Fin.card_Ioi, Fin.val_rev, Nat.sub_sub, Nat.add_comm 1]
  simp only [Finset.prod_const, hcard, Finset.prod_pow_eq_pow_sum]
  rw [Equiv.sum_comp Fin.revPerm Fin.val]
  congr 1
  exact (Fin.sum_univ_eq_sum_range id k).trans
    ((Finset.sum_range_id k).trans (Nat.choose_two_right k).symm)

/-- Uniform separation gives a lower bound for the Vandermonde determinant. -/
theorem le_norm_det_vandermonde {x : Fin k → F} {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ i j, i ≠ j → a ≤ ‖x j - x i‖) :
    a ^ k.choose 2 ≤ ‖(vandermonde x).det‖ := by
  rw [← prod_over_pairs_const, det_vandermonde]
  simp only [norm_prod]
  exact Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ => ha)) fun i _ =>
    Finset.prod_le_prod (fun _ _ => ha) fun j hj => hs i j (Finset.mem_Ioi.mp hj).ne

/-- An upper bound on the diameter gives an upper bound for the determinant. -/
theorem norm_det_vandermonde_le {x : Fin k → F} {b : ℝ}
    (hs : ∀ i j, i ≠ j → ‖x j - x i‖ ≤ b) :
    ‖(vandermonde x).det‖ ≤ b ^ k.choose 2 := by
  rw [← prod_over_pairs_const, det_vandermonde]
  simp only [norm_prod]
  exact Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _)) fun i _ =>
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => hs i j (Finset.mem_Ioi.mp hj).ne

end RSFBase
