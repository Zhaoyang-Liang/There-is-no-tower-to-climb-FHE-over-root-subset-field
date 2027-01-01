import Artifact.Support.Probability.UniformTail.Box
import Artifact.Support.Probability.CenteredGrid

/-! # From a uniform interval to a uniform midpoint grid

The right endpoint sum of a monotone function dominates its integral.
This is the one-sided distribution-function version of a bounded
perturbation. The two endpoints of every cell are accounted for.
-/

noncomputable section
namespace RSFBase.UniformTail
open MeasureTheory Set

variable {q : ℕ} {F : ℝ → ℝ} {a : ℝ}

private def cut (a t : ℝ) (q n : ℕ) := t-a + 2*a*n/q

theorem window_grid (hf : Monotone F) (ha : 0 < a) (hq : 0 < q) (t : ℝ) :
    window a F (t-a/q) ≤
      ∑ i : Fin q, uniformWeight i * F (t+2*a*midpoint i) := by
  have hp : (0:ℝ) < q := by positivity
  let x := cut a (t-a/q) q
  have h₀ : x 0 = t-a/q-a := by simp [x, cut]
  have h₁ : x q = t-a/q+a := by
    dsimp [x, cut]
    field_simp
    ring
  have hx (n : ℕ) : x (n+1) - x n = 2*a/q := by
    dsimp [x, cut]
    push_cast
    ring
  have hr (i : Fin q) : x (i.val+1) = t+2*a*midpoint i := by
    dsimp [x, cut, midpoint]
    push_cast
    field_simp
    ring
  have he : (∫ u in x 0..x q, F u) =
      ∑ i : Fin q, ∫ u in x i.val..x (i.val+1), F u := by
    rw [Fin.sum_univ_eq_sum_range (fun n => ∫ u in x n..x (n+1), F u)]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (a := x) (fun _ _ => hf.intervalIntegrable)).symm
  rw [window, ← h₀, ← h₁, he, div_le_iff₀ (by positivity), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h : x i.val ≤ x (i.val+1) := sub_nonneg.mp ((hx _).symm ▸ (by positivity : 0 ≤ 2*a/q))
  calc
    _ ≤ ∫ _ in x i.val..x (i.val+1), F (x (i.val+1)) :=
        intervalIntegral.integral_mono_on h hf.intervalIntegrable intervalIntegrable_const
          (fun _ hu => hf hu.2)
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hx, hr, uniformWeight]
      ring

theorem window_grid_signed (hf : Monotone F) (ha : a ≠ 0) (hq : 0 < q) (t : ℝ) :
    window |a| F (t-|a|/q) ≤
      ∑ i : Fin q, uniformWeight i * F (t-2*a*midpoint i) := by
  refine (window_grid hf (abs_pos.mpr ha) hq t).trans_eq ?_
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h]
    exact Finset.sum_congr rfl fun i _ => by ring_nf
  rw [abs_of_pos h]
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by
    simp only [uniformWeight, Fin.revPerm_apply, midpoint_rev]
    ring_nf)

end RSFBase.UniformTail
