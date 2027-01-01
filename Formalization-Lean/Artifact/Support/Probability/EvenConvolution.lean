import Artifact.Support.Probability.EvenMoments
import Mathlib.Data.Nat.Choose.Basic

/-! # Binomial convolution for Gaussian even moments -/

noncomputable section
namespace RSFBase
open scoped Nat

theorem evenMajorant_nonneg {v : ℝ} (hv : 0 ≤ v) (n : ℕ) : 0 ≤ evenMajorant v n := by
  unfold evenMajorant
  positivity

private theorem even_choose (k n : ℕ) (hk : k ≤ n) :
    (((2*n).choose (2*k)):ℝ) * ((2*k-1)‼ : ℝ) * ((2*(n-k)-1)‼ : ℝ) =
      (n.choose k:ℝ) * ((2*n-1)‼ : ℝ) := by
  have hc (a b : ℕ) (hab : b ≤ a) :
      (a.choose b:ℝ) * (b ! : ℝ) * ((a-b)!:ℝ) = (a ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hab
  have he := hc (2*n) (2*k) (by omega)
  rw [← Nat.mul_sub, evenMajorant_factorial, evenMajorant_factorial, evenMajorant_factorial] at he
  have hp : 0 < (2:ℝ)^n * (k ! : ℝ) * ((n-k)!:ℝ) := by positivity
  apply mul_left_cancel₀ hp.ne'
  calc
    _ = ((2*n).choose (2*k):ℝ) * (2^k * (k ! : ℝ) * ((2*k-1)‼ : ℝ)) *
        (2^(n-k) * ((n-k)!:ℝ) * ((2*(n-k)-1)‼ : ℝ)) := by
      rw [show (2:ℝ)^n = 2^k * 2^(n-k) by rw [← pow_add, Nat.add_sub_of_le hk]]
      ring
    _ = _ := by rw [he, ← hc n k hk]; ring

theorem evenMajorant_add (v w : ℝ) (n : ℕ) :
    evenMajorant (v+w) n =
      ∑ k ∈ Finset.range (n+1), evenMajorant v k * evenMajorant w (n-k) *
        ((2*n).choose (2*k):ℝ) := by
  rw [evenMajorant, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he := even_choose k n (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [evenMajorant, evenMajorant]
  linear_combination -(v^k * w^(n-k)) * he

theorem sum_even_only (f : ℕ → ℝ) (n : ℕ) (ho : ∀ k, k < n → f (2*k+1) = 0) :
    ∑ l ∈ Finset.range (2*n+1), f l = ∑ k ∈ Finset.range (n+1), f (2*k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ho n n.lt_succ_self, add_zero, ih (fun k hk => ho k (by omega)),
      Finset.sum_range_succ (fun k => f (2*k)) (n+1)]
    congr 2

end RSFBase
