import Artifact.Article.Bases.DerivativeRatio
import Artifact.Article.Fields.CyclicRootDistance
import Artifact.Support.RootSubsetFields.TupleRadial
import Artifact.Support.Analysis.RadialSum
import Artifact.Support.Combinatorics.RadialProduct

/-! # Upper bound for the extension from subsets to all ordered tuples -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields
open scoped Matrix.Norms.L2Operator

variable {m k : ℕ}

/-- An explicit constant independent of the number of roots. -/
def tupleExtensionUpper (k : ℕ) : ℝ :=
  (k : ℝ) ^ k * ((10 ^ (2 * k) * 2 ^ (2 * ((k - 1) * (k - 2)))) *
    (4 * 16 ^ (4 * k)) ^ (k - 1))

theorem tupleExtensionUpper_pos (hk : 2 ≤ k) : 0 < tupleExtensionUpper k := by
  have : 0 < k := by omega
  unfold tupleExtensionUpper
  positivity

/-- Cyclic separation bounds the product of the k-1 independent distance sums.
The sum of their exponents is exactly binomial(k,2). -/
theorem trinomial_prod_sum_radialWeight_le (hm : 2 ≤ m) (hev : Even m) (hk : 2 ≤ k)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i) (i : Fin m) :
    (∏ a : Fin (k - 1), ∑ j ∈ Finset.univ.erase i, radialWeight k a.val ‖v j - v i‖) ≤
      (4 * 16 ^ (4 * k)) ^ (k - 1) * (m : ℝ) ^ (k.choose 2) := by
  have hl (j : Fin m) (_ : j ≠ i) : (cyclicDistance i j : ℝ) / m ≤ ‖v j - v i‖ :=
    (root_cyclic_distance hm hev v hr hv i j).1
  have hu (j : Fin m) (_ : j ≠ i) : ‖v j - v i‖ ≤ 16 := by
    refine (root_cyclic_distance hm hev v hr hv i j).2.trans ?_
    exact mul_le_of_le_one_right (by norm_num)
      (div_le_one_of_le₀ (by exact_mod_cast (cyclicDistance_le_half i j).trans (Nat.div_le_self _ _))
        (Nat.cast_nonneg _))
  calc
    _ ≤ ∏ a : Fin (k - 1), 4 * 16 ^ (4 * k) * (m : ℝ) ^ max 1 (2 * (k - 2) - 4 * a.val) := by
      refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ =>
        radialWeight_nonneg _ _ (norm_nonneg _)) ?_
      exact fun a _ => sum_radialWeight_le a i (fun j => ‖v j - v i‖) hl hu
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, sum_radial_exponents hk]

/-- Sort the other labels by radius, then drop the order and distinctness
constraints in a sum of nonnegative quantities. -/
theorem tupleExtension_const_row_sq_upper (hm : 2 ≤ m) (hev : Even m) (hk : 2 ≤ k)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i) (i : Fin m) :
    (∑ T, ‖tupleExtension k v (fun _ => i) T‖ ^ 2) ≤
      (10 ^ (2 * k) * 2 ^ (2 * ((k - 1) * (k - 2)))) *
        ((4 * 16 ^ (4 * k)) ^ (k - 1) * (m : ℝ) ^ (k.choose 2)) := by
  let d (j : Fin m) := ‖v j - v i‖
  let W := fun (a : Fin (k - 1)) (j : Fin m) => radialWeight k a.val (d j)
  let F := fun T => ‖tupleExtension k v (fun _ => i) T‖ ^ 2
  have hi := sector_labeling_injective hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (trinomial_prod_sum_radialWeight_le hm hev hk v hr hv i) (by positivity))
  refine sum_le_prod_sum_of_sorted i d W F (by positivity)
    (fun _ _ => radialWeight_nonneg _ _ (norm_nonneg _)) ?_ ?_
  · intro T hiT
    have hz : tupleExtension k v (fun _ => i) T = 0 := by
      rw [tupleExtension_const, complementEval_eq_zero_of_notMem v i T hiT,
        zero_pow (by omega), zero_div]
    simp [F, hz]
  · intro T hiT t ht hs
    exact norm_sq_tupleExtension_const_le hi hk T hiT t ht 10 (by norm_num)
      (fun j _ => (trinomial_derivative_ratio hm hev v hr hi i j).2) hs

/-- The squared Euclidean operator norm grows at most like m to the
binomial(k,2) power, with an explicit factor depending only on k. -/
theorem tupleExtension_norm_sq_upper (hm : 2 ≤ m) (hev : Even m) (hk : 2 ≤ k)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i) :
    ‖tupleExtension k v‖ ^ 2 ≤ tupleExtensionUpper k * (m : ℝ) ^ (k.choose 2) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, _, _, hu⟩ := tupleExtension_norm_sq_bounds v (by omega : 0 < k)
  unfold tupleExtensionUpper
  rw [mul_assoc, mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left
    (tupleExtension_const_row_sq_upper hm hev hk v hr hv i) (by positivity))

end RSF
