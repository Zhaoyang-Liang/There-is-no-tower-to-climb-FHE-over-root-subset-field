import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Accumulation of local errors along a finite chain -/

namespace RSFBase.NoiseAnalysis

/-- Step j maps state j to state j+1. Each local error is multiplied only
by Lipschitz constants of later steps. -/
theorem iterate_bound (E L b : ℕ → ℝ) (n : ℕ) (hL : ∀ i < n, 0 ≤ L i)
    (h : ∀ i < n, E (i+1) ≤ L i * E i + b i) :
    E n ≤ E 0 * ∏ i ∈ Finset.range n, L i +
      ∑ j ∈ Finset.range n, b j * ∏ i ∈ Finset.Ico (j+1) n, L i := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (h n (by omega)).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (ih (fun i hi => hL i (by omega)) (fun i hi => h i (by omega)))
        (hL n (by omega))) le_rfl).trans_eq ?_)
    have he : (∑ j ∈ Finset.range n, b j * ∏ i ∈ Finset.Ico (j+1) (n+1), L i) =
        (∑ j ∈ Finset.range n, b j * ∏ i ∈ Finset.Ico (j+1) n, L i) * L n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_Ico_succ_top (show j+1 ≤ n from Finset.mem_range.mp hj), mul_assoc]
    rw [Finset.prod_range_succ, Finset.sum_range_succ, he, Finset.Ico_self, Finset.prod_empty]
    ring

theorem local_error_chain {E : Type*} [NormedAddCommGroup E] (u v : ℕ → E)
    (f : ℕ → E → E) (L b : ℕ → ℝ) (n : ℕ)
    (hL : ∀ i < n, 0 ≤ L i) (hu : ∀ i < n, u (i+1) = f i (u i))
    (hf : ∀ i < n, ‖f i (v i) - f i (u i)‖ ≤ L i * ‖v i - u i‖)
    (hv : ∀ i < n, ‖v (i+1) - f i (v i)‖ ≤ b i) :
    ‖v n - u n‖ ≤ ‖v 0 - u 0‖ * ∏ i ∈ Finset.range n, L i +
      ∑ j ∈ Finset.range n, b j * ∏ i ∈ Finset.Ico (j+1) n, L i := by
  apply iterate_bound (fun i => ‖v i - u i‖) L b n hL
  intro i hi
  rw [hu i hi, add_comm _ (b i)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f i (v i)) _).trans (add_le_add (hv i hi) (hf i hi))

theorem square_shift_lipschitz {E : Type*} [NormedCommRing E]
    (x y c : E) {ρ : ℝ} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    ‖(x ^ 2 + c) - (y ^ 2 + c)‖ ≤ 2 * ρ * ‖x - y‖ := by
  rw [add_sub_add_right_eq_sub, sq_sub_sq, two_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add hx hy)) (norm_nonneg _))

end RSFBase.NoiseAnalysis
