import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # A series criterion for truncated-exponential comparison

The comparison in Lemma 4 of He, Tkocz and Wyczesany (arXiv:2305.06235)
can be certified with partial sums of coefficients. This avoids a mesh
in the truncation parameter.
-/

noncomputable section
namespace RSFBase.UniformTail
open Real Finset MeasureTheory Filter

def logCoeff (n : ℕ) := ∑ i ∈ range (n+1),
  (1:ℝ) / (((i:ℝ)+1) * (((n-i:ℕ):ℝ)+1))

theorem logCoeff_nonneg (n : ℕ) : 0 ≤ logCoeff n := by unfold logCoeff; positivity

theorem logSq_series {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun n => logCoeff n * x^(n+2)) (log (1-x)^2) := by
  have h := hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hx).trans_lt hx')
  have hs := hasSum_sum_range_mul_of_summable_norm h.summable.norm h.summable.norm
  rw [h.tsum_eq, neg_mul_neg, ← sq] at hs
  refine hs.congr_fun (fun n => ?_)
  rw [logCoeff, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have he : x^(n+2) = x^(i+1) * x^(n-i+1) := by
    rw [← pow_add]
    congr 1
    have := mem_range.mp hi
    omega
  rw [he]
  field_simp

def difference (t p : ℝ) (n : ℕ) : ℝ :=
  logCoeff n * (3*t^2 / ((n:ℝ)+3) - p^(n+2))

def PrefixNonneg (t p : ℝ) : Prop := ∀ N, 0 ≤ ∑ n ∈ range N, difference t p n

theorem weighted_prefix {t p : ℝ} (hc : PrefixNonneg t p) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (N : ℕ) :
    0 ≤ ∑ n ∈ range N, difference t p n * x^(n+3) := by
  refine le_trans (mul_nonneg (hc N) (pow_nonneg hx (N+3))) ?_
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, add_mul]
    have hs := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx hx' (by omega : N+3 ≤ N+1+3)) (hc (N+1))
    rw [sum_range_succ, add_mul, add_mul] at hs
    exact hs.trans (add_le_add ih le_rfl)

theorem logSq_partial {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (N : ℕ) :
    ∑ n ∈ range N, logCoeff n * (x^(n+3)/((n:ℝ)+3)) ≤
      ∫ u in (0:ℝ)..x, log (1-u)^2 := by
  let f := fun n (u : ℝ) => logCoeff n * u^(n+2)
  have hf (n) : Continuous (f n) := by unfold f; fun_prop
  have ha : ContinuousOn (fun u => log (1-u)^2) (Set.uIcc 0 x) := by
    rw [Set.uIcc_of_le hx]
    refine (ContinuousOn.log (by fun_prop : ContinuousOn (fun u : ℝ => 1-u) _)
      (fun y hy => by dsimp; linarith [hy.2])).pow 2
  calc
    _ = ∫ u in (0:ℝ)..x, ∑ n ∈ range N, f n u := by
      rw [intervalIntegral.integral_finsetSum (fun n _ => (hf n).intervalIntegrable _ _)]
      refine sum_congr rfl fun n _ => ?_
      rw [show f n = (fun u : ℝ => logCoeff n * u^(n+2)) by rfl,
        intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega : n+2+1 ≠ 0), sub_zero]
      push_cast
      ring
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on hx
        ((continuous_finsetSum _ (fun n _ => hf n)).intervalIntegrable _ _)
        (ha.intervalIntegrable) ?_
      intro u hu
      have hs := logSq_series hu.1 (hu.2.trans_lt hx')
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun n _ => mul_nonneg (logCoeff_nonneg _)
        (pow_nonneg hu.1 _))

theorem logSq_bound {t p : ℝ} (hc : PrefixNonneg t p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    x * log (1-p*x)^2 ≤ 3*t^2 * ∫ u in (0:ℝ)..x, log (1-u)^2 := by
  have hs := (logSq_series (mul_nonneg hp hx) ((mul_le_of_le_one_left hx hp').trans_lt hx')).mul_left x
  refine le_of_tendsto_of_tendsto' hs.tendsto_sum_nat tendsto_const_nhds (fun N => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (logSq_partial hx hx' N) (by positivity))
  rw [mul_sum, ← sub_nonneg, ← sum_sub_distrib]
  refine (weighted_prefix hc hx hx'.le N).trans_eq ?_
  refine sum_congr rfl fun n _ => ?_
  rw [difference, mul_pow, show x^(n+3) = x^(n+2)*x by rw [← pow_succ]]
  ring

end RSFBase.UniformTail
