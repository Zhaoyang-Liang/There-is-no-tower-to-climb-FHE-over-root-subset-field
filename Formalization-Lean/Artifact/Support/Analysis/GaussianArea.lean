import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Rational enclosures for an unnormalized Gaussian integral

Integration of the alternating Taylor polynomials exchanges the two
bounds. This proof does not assume that the initial terms decrease.
-/

noncomputable section
namespace RSFBase
open MeasureTheory Real
open scoped Nat

def altExp (n : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (n+1), (-x)^l / (l ! : ℝ)

theorem altExp_continuous (n : ℕ) : Continuous (altExp n) := by
  unfold altExp
  fun_prop

theorem altExp_succ (n : ℕ) (x : ℝ) :
    altExp (n+1) x = 1 - ∫ t in (0:ℝ)..x, altExp n t := by
  unfold altExp
  rw [intervalIntegral.integral_finsetSum (f := fun l t => (-t)^l / (l ! : ℝ))
    (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _),
    Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hp (t : ℝ) (m : ℕ) : (-t)^m = (-1:ℝ)^m * t^m := by rw [← mul_pow, neg_one_mul]
  rw [hp x, intervalIntegral.integral_div, show (fun t : ℝ => (-t)^l) =
      (fun t : ℝ => (-1:ℝ)^l*t^l) from funext (fun t => hp t l)]
  simp only [
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, sub_zero]
  field_simp

theorem altExp_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    altExp (2*n+1) x ≤ exp (-x) ∧ exp (-x) ≤ altExp (2*n) x := by
  have he (a : ℝ) : (∫ t in (0:ℝ)..a, exp (-t)) = 1 - exp (-a) := by
    rw [intervalIntegral.integral_comp_neg exp, integral_exp, neg_zero, exp_zero]
  have hc : Continuous (fun x : ℝ => exp (-x)) := by fun_prop
  have h : ∀ m : ℕ, ∀ a : ℝ, 0 ≤ a → exp (-a) ≤ altExp (2*m) a := by
    intro m
    induction m with
    | zero =>
      intro a ha
      simpa [altExp] using exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    | succ m ih =>
      intro a ha
      rw [show 2*(m+1) = 2*m+1+1 by omega, altExp_succ]
      have ht (b : ℝ) (hb : 0 ≤ b) : altExp (2*m+1) b ≤ exp (-b) := by
        rw [altExp_succ]
        have hi := intervalIntegral.integral_mono_on (μ := volume) hb
          (hc.intervalIntegrable _ _) ((altExp_continuous (2*m)).intervalIntegrable _ _)
          (fun t ht => ih t ht.1)
        rw [he] at hi
        linarith
      have hi := intervalIntegral.integral_mono_on (μ := volume) ha
        ((altExp_continuous (2*m+1)).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
        (fun t ht' => ht t ht'.1)
      rw [he] at hi
      linarith
  refine ⟨?_, h n x hx⟩
  rw [altExp_succ]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hx
    (hc.intervalIntegrable _ _) ((altExp_continuous (2*n)).intervalIntegrable _ _)
    (fun t ht => h n t ht.1)
  rw [he] at hi
  linarith

def gaussianArea (s x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, exp (-(t^2 / s))

def areaPoly (n : ℕ) (s x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (n+1), x * (-(x^2/s))^l / ((l ! : ℝ) * (2*l+1:ℝ))

theorem areaPoly_eq (n : ℕ) (s x : ℝ) :
    areaPoly n s x = ∫ t in (0:ℝ)..x, altExp n (t^2 / s) := by
  unfold altExp areaPoly
  rw [intervalIntegral.integral_finsetSum (f := fun l t => (-(t^2/s))^l / (l ! : ℝ))
    (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h (t : ℝ) : (-(t^2/s))^l = (-1/s)^l * t^(2*l) := by
    rw [pow_mul, ← mul_pow]
    ring_nf
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ]
  push_cast
  field_simp

theorem gaussianArea_bounds (n : ℕ) {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    areaPoly (2*n+1) s x ≤ gaussianArea s x ∧
    gaussianArea s x ≤ areaPoly (2*n) s x := by
  rw [areaPoly_eq, areaPoly_eq, gaussianArea]
  have ha (m) : Continuous (fun t : ℝ => altExp m (t^2/s)) :=
    (altExp_continuous _).comp (by fun_prop : Continuous (fun t : ℝ => t^2/s))
  have he : Continuous (fun t : ℝ => exp (-(t^2/s))) := by fun_prop
  exact ⟨intervalIntegral.integral_mono_on hx ((ha _).intervalIntegrable _ _)
      (he.intervalIntegrable _ _) (fun _ _ => (altExp_bounds n (by positivity)).1),
    intervalIntegral.integral_mono_on hx (he.intervalIntegrable _ _)
      ((ha _).intervalIntegrable _ _) (fun _ _ => (altExp_bounds n (by positivity)).2)⟩

end RSFBase
