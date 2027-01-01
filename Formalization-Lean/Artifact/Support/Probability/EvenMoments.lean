import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Comparison of even moments with Gaussian moments

The finite mixture may contain both signs, or just magnitudes. Only
the symmetric exponential moment enters the comparison.
-/

noncomputable section
namespace RSFBase
open Real Filter
open scoped Nat Topology

/-- The exact 2n-th moment of a centered real Gaussian of variance v.
The case n = 0 uses 0‼ = 1. -/
def evenMajorant (v : ℝ) (n : ℕ) := ((2*n-1)‼ : ℝ) * v^n

theorem evenMajorant_zero (v : ℝ) : evenMajorant v 0 = 1 := by simp [evenMajorant]
theorem evenMajorant_one (v : ℝ) : evenMajorant v 1 = v := by simp [evenMajorant]

theorem evenMajorant_succ (v : ℝ) (n : ℕ) :
    evenMajorant v (n+1) = (2*n+1 : ℝ) * v * evenMajorant v n := by
  rw [evenMajorant, evenMajorant, show 2*(n+1)-1 = 2*n+1 by omega,
    Nat.doubleFactorial_add_one, pow_succ]
  push_cast
  ring

theorem evenMajorant_factorial (n : ℕ) :
    (((2*n)!) : ℝ) = 2^n * (n ! : ℝ) * ((2*n-1)‼ : ℝ) := by
  have h : ∀ m : ℕ, m ! = m‼ * (m-1)‼ := by
    rintro (_|m)
    · rfl
    · exact Nat.factorial_eq_mul_doubleFactorial m
  exact_mod_cast (h (2*n)).trans (by rw [Nat.doubleFactorial_two_mul])

variable {I : Type*} [Fintype I]

def evenMoment (w z : I → ℝ) (n : ℕ) := ∑ i, w i * z i ^ (2*n)

def symmetricMGF (w z : I → ℝ) (t : ℝ) := ∑ i, w i * cosh (t*z i)

theorem even_to_mgf {w z : I → ℝ} {v : ℝ}
    (h : ∀ n, evenMoment w z n ≤ evenMajorant v n) (t : ℝ) :
    symmetricMGF w z t ≤ exp (v*t^2/2) := by
  have ha : HasSum (fun n => ∑ i, w i * ((t*z i)^(2*n) / ((2*n)!:ℝ)))
      (symmetricMGF w z t) := hasSum_sum fun i _ => (hasSum_cosh _).mul_left _
  rw [exp_eq_exp_ℝ]
  refine hasSum_le (fun n => ?_) ha (NormedSpace.expSeries_div_hasSum_exp _)
  have he : (∑ i, w i * ((t*z i)^(2*n) / ((2*n)!:ℝ))) =
      t^(2*n) * evenMoment w z n / ((2*n)!:ℝ) := by
    unfold evenMoment
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  rw [he]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h n)
    (by rw [pow_mul]; positivity : 0 ≤ t^(2*n))) (by positivity : (0:ℝ) ≤ (2*n)!)).trans_eq ?_
  have hd : (0:ℝ) < ((2*n-1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  rw [evenMajorant_factorial, evenMajorant, pow_mul, div_pow, mul_pow]
  field_simp

theorem even_step {w z : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {v : ℝ} {n : ℕ} (hb : ∀ i, z i ^ 2 ≤ (2*n+1:ℝ)*v)
    (hv : 0 ≤ v) (hn : evenMoment w z n ≤ evenMajorant v n) :
    evenMoment w z (n+1) ≤ evenMajorant v (n+1) := by
  rw [evenMajorant_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ (2*n+1:ℝ)*v))
  unfold evenMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show 2*(n+1) = 2*n+2 by omega, pow_add, ← mul_assoc, mul_comm ((2*n+1:ℝ)*v)]
  exact mul_le_mul_of_nonneg_left (hb i) (mul_nonneg (hw i) (by rw [pow_mul]; positivity))

/-- A support radius ≤ √(3v) makes the second moment sufficient. -/
theorem even_of_bounded {w z : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    {v : ℝ} (hv : 0 ≤ v) (h₂ : evenMoment w z 1 ≤ v) (hb : ∀ i, z i ^ 2 ≤ 3*v) :
    ∀ n, evenMoment w z n ≤ evenMajorant v n := by
  intro n
  induction n with
  | zero => simp [evenMajorant_zero, evenMoment, hm]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; simpa [evenMajorant_one] using h₂
    · refine even_step hw (fun i => (hb i).trans ?_) hv ih
      exact mul_le_mul_of_nonneg_right (by
        have h : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        linarith) hv


theorem cosh_lower (x : ℝ) : 1 + x^2/2 ≤ cosh x := by
  have h := (hasSum_cosh x).summable.sum_le_tsum (Finset.range 2)
    (fun n _ => by rw [pow_mul]; positivity)
  rw [(hasSum_cosh x).tsum_eq] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

/-- The best scalar proxy, whenever the even moment estimates hold. -/
theorem least_proxy {w z : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (h : ∀ n, evenMoment w z n ≤ evenMajorant (evenMoment w z 1) n) :
    IsLeast {v : ℝ | ∀ t, symmetricMGF w z t ≤ exp (v*t^2/2)} (evenMoment w z 1) := by
  refine ⟨even_to_mgf h, ?_⟩
  intro v hv
  have hv' : ∀ t, symmetricMGF w z t ≤ exp (v*t^2/2) := hv
  have hd : HasDerivAt (fun s : ℝ => exp (v*s)) v 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).const_mul v).exp
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have he : 1 + evenMoment w z 1 * s ≤ exp (v*s) := by
    have ha := hv' (√(2*s))
    rw [sq_sqrt (by positivity), show v*(2*s)/2 = v*s by ring] at ha
    refine le_trans ?_ ha
    calc
      _ = ∑ i, w i * (1 + (√(2*s)*z i)^2 / 2) := by
        simp only [evenMoment, mul_one, mul_pow, sq_sqrt (by positivity : 0 ≤ 2*s)]
        conv_lhs => rw [← hm]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cosh_lower _) (hw i)
  simp only [smul_eq_mul, zero_add, mul_zero, exp_zero, ← div_eq_inv_mul]
  exact (le_div_iff₀ hs').mpr (by linarith)

end RSFBase
