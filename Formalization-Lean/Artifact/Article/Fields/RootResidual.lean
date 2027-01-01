import Artifact.Support.Polynomial.Residual
import Artifact.Article.Fields.RootLocations

/-! # Certified complex approximations to every trinomial root -/

namespace RSF

open Polynomial

/-- Outside the open unit disk the derivative has modulus at least m - 1.
The resulting estimate applies to the approximations themselves. -/
theorem trinomial_root_of_residual {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : 1 ≤ ‖z‖)
    {δ : ℝ} (hδ : 0 < δ)
    (hr : (m : ℝ) * ‖z ^ m - z + 2‖ < δ * (m - 1 : ℝ)) :
    ∃ w : ComplexRoots m, ‖w.val - z‖ < δ := by
  let p := (trinomial m).map (algebraMap ℚ ℂ)
  have hd : (m : ℝ) - 1 ≤ ‖p.derivative.eval z‖ := by
    have hp : p.derivative.eval z = (m : ℂ) * z ^ (m - 1) - 1 := by
      simp [p, trinomial, derivative_X_pow]
    rw [hp]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_mul, Complex.norm_natCast, norm_pow, norm_one]
    exact sub_le_sub_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_pow₀ hz)) _
  have h : (p.natDegree : ℝ) * ‖p.eval z‖ < δ * ‖p.derivative.eval z‖ := by
    have hdeg : p.natDegree = m := (natDegree_map _).trans (trinomial_degree hm)
    have hp : p.eval z = z ^ m - z + 2 := by simp [p, trinomial]
    rw [hdeg, hp]
    exact hr.trans_le (mul_le_mul_of_nonneg_left hd hδ.le)
  obtain ⟨w, hw, he⟩ := RSFBase.exists_root_of_residual_lt (IsAlgClosed.splits p) hδ h
  refine ⟨⟨w, mem_rootSet.mpr ⟨(trinomial_irreducible hm).ne_zero, ?_⟩⟩, he⟩
  exact (eval_map_algebraMap (trinomial m) w).symm.trans hw

/-- The residual and pairwise separation certify a bijection with the true
roots. The approximate nodes can be listed in any order. -/
theorem certify_trinomial_nodes {m : ℕ} (hm : 2 ≤ m) (hM : m ≤ 74) (z : Fin m → ℂ)
    (hlo : ∀ i, 1 ≤ ‖z i‖) (hr : ∀ i, ‖z i ^ m - z i + 2‖ ≤ 1 / 10 ^ 20)
    (hsep : ∀ i j, i ≠ j → 1 / 100 ≤ ‖z i - z j‖) :
    ∃ e : Fin m ≃ ComplexRoots m, ∀ i, ‖(e i).val - z i‖ ≤ 1 / 10 ^ 18 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hM' : (m : ℝ) ≤ 74 := by exact_mod_cast hM
  have hn (i : Fin m) : ∃ w : ComplexRoots m, ‖w.val - z i‖ < 1 / 10 ^ 18 := by
    refine trinomial_root_of_residual hm (hlo i) (by norm_num) ?_
    calc
      _ ≤ 74 * (1 / 10 ^ 20 : ℝ) := mul_le_mul hM' (hr i) (norm_nonneg _) (by norm_num)
      _ < (1 / 10 ^ 18 : ℝ) * 1 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  choose f hf using hn
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hb : ‖z i - z j‖ < 1 / 10 ^ 18 + 1 / 10 ^ 18 := by
      calc
        _ = ‖z i - (f i).val + ((f i).val - z j)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ < _ := add_lt_add (by rw [norm_sub_rev]; exact hf i) (by rw [hij]; exact hf j)
    exact (show ¬ (1 / 100 : ℝ) < 1 / 10 ^ 18 + 1 / 10 ^ 18 by norm_num)
      ((hsep i j hne).trans_lt hb)
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_fin, card_complexRoots hm]⟩
  exact ⟨Equiv.ofBijective f hbij, fun i => (hf i).le⟩

end RSF
