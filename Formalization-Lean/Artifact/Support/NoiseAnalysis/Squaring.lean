import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # An exact decomposition and a deterministic bound for repeated squaring -/

noncomputable section
namespace RSFBase.NoiseAnalysis

def squareWeight (z : ℂ) (n i : ℕ) := (2:ℂ) ^ (n - i) * z ^ (2^n - 2^i)

def squareError (z : ℂ) (a : ℕ → ℂ) (i : ℕ) := a i - z ^ (2 ^ i)

def squareInjection (z : ℂ) (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => a 0 - z
  | i+1 => a (i+1) - a i ^ 2

theorem squareError_succ (z : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    squareError z a (n+1) = (2 * z ^ (2 ^ n)) * squareError z a n +
      squareInjection z a (n+1) + squareError z a n ^ 2 := by
  simp only [squareError, squareInjection, pow_succ (2:ℕ) n, pow_mul]
  ring

private theorem squareWeight_succ (z : ℂ) {i n : ℕ} (hi : i ≤ n) :
    squareWeight z (n+1) i = (2 * z ^ (2 ^ n)) * squareWeight z n i := by
  have h : (2:ℕ)^i ≤ 2^n := Nat.pow_le_pow_right (by decide) hi
  rw [squareWeight, squareWeight, show n+1-i = n-i+1 by omega,
    pow_succ (2:ℂ), pow_succ (2:ℕ) n, show 2^n * 2 - 2^i = 2^n + (2^n - 2^i) by omega, pow_add]
  ring

/-- The first sum is linear in the local injections. The second is exact. -/
theorem repeated_squaring (z : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    squareError z a n =
        (∑ i ∈ Finset.range (n+1), squareWeight z n i * squareInjection z a i) +
        ∑ i ∈ Finset.range n, squareWeight z n (i+1) * squareError z a i ^ 2 := by
  induction n with
  | zero => simp [squareError, squareWeight, squareInjection]
  | succ n ih =>
    have hw : squareWeight z (n+1) (n+1) = 1 := by simp [squareWeight]
    rw [Finset.sum_range_succ, Finset.sum_range_succ
      (fun i => squareWeight z (n+1) (i+1) * squareError z a i ^ 2) n, hw, one_mul, one_mul,
      squareError_succ]
    have he (s : Finset ℕ) (j : ℕ → ℕ) (f : ℕ → ℂ) (hj : ∀ i ∈ s, j i ≤ n) :
        (∑ i ∈ s, squareWeight z (n+1) (j i) * f i) =
          2 * z ^ (2 ^ n) * ∑ i ∈ s, squareWeight z n (j i) * f i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [squareWeight_succ z (hj i hi), mul_assoc]
    rw [he (Finset.range (n+1)) (fun i => i) (squareInjection z a) (fun i hi =>
          Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
      he (Finset.range n) (fun i => i+1) (fun i => squareError z a i ^ 2) (fun i hi => Finset.mem_range.mp hi)]
    conv_lhs => lhs; lhs; rhs; rw [ih]
    ring

def squareBound (z : ℂ) (d₀ : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => d₀
  | i+1 => (2 * ‖z ^ (2^i)‖ + squareBound z d₀ w i) * squareBound z d₀ w i + w (i+1)

theorem repeated_squaring_bound (z : ℂ) (a : ℕ → ℂ) {n : ℕ} {d₀ : ℝ} {w : ℕ → ℝ}
    (h₀ : ‖squareError z a 0‖ ≤ d₀)
    (hw : ∀ i < n, ‖squareInjection z a (i+1)‖ ≤ w (i+1)) :
    ‖squareError z a n‖ ≤ squareBound z d₀ w n := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have he := ih (fun i hi => hw i (by omega))
    have hf : squareError z a (n+1) =
        (2 * z ^ (2^n) + squareError z a n) * squareError z a n + squareInjection z a (n+1) := by
      rw [squareError_succ]; ring
    rw [hf, squareBound]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hw n (by omega)))
    rw [norm_mul]
    refine mul_le_mul ((norm_add_le _ _).trans (add_le_add ?_ he)) he
      (norm_nonneg _) (add_nonneg (by positivity) ((norm_nonneg _).trans he))
    simp

end RSFBase.NoiseAnalysis
