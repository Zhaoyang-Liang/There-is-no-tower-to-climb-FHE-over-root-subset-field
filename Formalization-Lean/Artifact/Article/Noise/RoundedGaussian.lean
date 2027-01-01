import Artifact.Article.Noise.GaussianMoments
import Artifact.Support.Analysis.RoundingStability

/-! # Truncate before rounding (n:lem:rounded)

The input law is specified by its density on the closed truncation
interval. Bin boundaries form a null set, so the open-bin identities
also prove the result for the actual ties-to-even convention.
-/

noncomputable section
namespace RSF.Rounded
open MeasureTheory RSFBase Real

def kernel (x : ℝ) := exp (-(x^2 / (512/25)))
def edge (k : ℕ) := left cut k

theorem edge_succ (k : ℕ) : edge (k+1) = cut k := by simp [edge, left]
theorem edge_zero : edge 0 = 0 := by simp [edge, left]
theorem edge_last : edge 20 = 96/5 := by norm_num [edge, left, cut, cutoff]

theorem bin (k : ℕ) (hk : k < 20) :
    (k:ℝ) - 1/2 ≤ edge k ∧ edge k ≤ edge (k+1) ∧ edge (k+1) ≤ (k:ℝ) + 1/2 := by
  rw [edge_succ]
  have hu : cutoff k ≤ 10*k + 5 := by unfold cutoff; omega
  have h₁ : (cutoff k:ℝ) ≤ 10*k + 5 := by exact_mod_cast hu
  have h₂ : (10:ℝ)*k ≤ (cutoff k:ℝ) := by
    exact_mod_cast (show 10*k ≤ cutoff k by unfold cutoff; omega)
  by_cases hz : k = 0
  · subst k; rw [edge_zero]; norm_num [cut, cutoff]
  have h₃ : (cutoff (k-1):ℝ) + 5 = 10*k := by
    exact_mod_cast (show cutoff (k-1) + 5 = 10*k by unfold cutoff; omega)
  rw [edge, left, ite_eq_right hz, cut, cut]
  constructor
  · linarith
  constructor <;> linarith

theorem kernel_bin (k : ℕ) :
    ∫ x in edge k..edge (k+1), kernel x = cum k - left cum k := by
  have hc : Continuous kernel := by unfold kernel; fun_prop
  rw [← intervalIntegral.integral_interval_sub_left (a := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), edge_succ]
  by_cases hz : k = 0
  · subst k; simp [edge_zero, left, cum, gaussianArea, kernel]
  · rw [edge, left, ite_eq_right hz, left, ite_eq_right hz]
    rfl

private theorem pieces (g : ℝ → ℝ) (v : ℕ → ℝ)
    (h : ∀ (k : ℕ), k < 20 → ∀ x : ℝ, |x - k| < 1/2 → g x = kernel x * v k) :
    IntervalIntegrable g volume 0 (96/5) ∧
    (∫ x in (0:ℝ)..96/5, g x) = ∑ i : Fin 20, (cum i.val - left cum i.val) * v i.val := by
  have he (k : ℕ) (hk : k < 20) : Set.EqOn g (fun x => kernel x * v k)
      (Set.uIoo (edge k) (edge (k+1))) := by
    obtain ⟨hl,hm,hu⟩ := bin k hk
    rw [Set.uIoo_of_le hm]
    intro x hx
    exact h k hk x (abs_lt.mpr (by constructor <;> linarith [hx.1, hx.2]))
  have hi (k) (hk : k < 20) : IntervalIntegrable g volume (edge k) (edge (k+1)) :=
    (intervalIntegrable_congr_uIoo (he k hk)).mpr
      ((by unfold kernel; fun_prop : Continuous _).intervalIntegrable _ _)
  rw [← edge_zero, ← edge_last]
  refine ⟨IntervalIntegrable.trans_iterate hi, ?_⟩
  rw [← intervalIntegral.sum_integral_adjacent_intervals hi,
    Fin.sum_univ_eq_sum_range (fun k => (cum k - left cum k) * v k)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_congr_uIoo (he k (Finset.mem_range.mp hk)),
    intervalIntegral.integral_mul_const, kernel_bin]

def integrand (f : ℝ → ℝ) (x : ℝ) : ℝ := kernel x * f (roundTiesToEven x)

/-- Normalized integral for σ = 16/5, truncated at 96/5. -/
def expectation (f : ℝ → ℝ) : ℝ :=
  (∫ x in (-(96/5):ℝ)..96/5, integrand f x) / (∫ x in (-(96/5):ℝ)..96/5, kernel x)

theorem normalization : (∫ x in (-(96/5):ℝ)..96/5, kernel x) = 2 * cum 19 := by
  have hc : Continuous kernel := by unfold kernel; fun_prop
  have hs : (fun x => kernel (-x)) = kernel := by funext x; simp [kernel]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := 96/5) kernel
  rw [hs, neg_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← h, ← two_mul, cum]
  rw [show cut 19 = 96/5 by norm_num [cut, cutoff]]
  rfl

theorem expectation_eq (f : ℝ → ℝ) :
    expectation f = ∑ i, weight i * ((f (mag i) + f (-mag i))/2) := by
  obtain ⟨hi, he⟩ := pieces (integrand f) (fun k => f k) (by
    intro k _ x hx
    have hr : roundTiesToEven x = k := roundTiesToEven_eq_of_lt_half (by simpa using hx)
    simp [integrand, hr])
  obtain ⟨hi', he'⟩ := pieces (fun x => integrand f (-x)) (fun k => f (- (k:ℝ))) (by
    intro k _ x hx
    have hr : roundTiesToEven (-x) = -(k:ℤ) := roundTiesToEven_eq_of_lt_half (by
      rw [Int.cast_neg, Int.cast_natCast, neg_sub_neg, abs_sub_comm]
      exact hx)
    simp [integrand, hr, kernel])
  have hi'' : IntervalIntegrable (integrand f) volume (-(96/5)) 0 := by
    rw [IntervalIntegrable.iff_comp_neg, neg_neg, neg_zero]
    exact hi'.symm
  rw [intervalIntegral.integral_comp_neg (integrand f), neg_zero] at he'
  rw [expectation, normalization, ← intervalIntegral.integral_add_adjacent_intervals hi'' hi,
    he, he', ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight, mag]
  ring

theorem expectation_second : expectation (fun x => x^2) = variance := by
  simp only [expectation_eq, variance, moment, evenMoment, mul_one, neg_sq, add_self_div_two]

theorem expectation_exp (t : ℝ) : expectation (fun x => exp (t*x)) = symmetricMGF weight mag t := by
  simp only [expectation_eq, symmetricMGF, cosh_eq, mul_neg]

theorem rounded_gaussian :
    let v := expectation (fun x => x^2)
    IsLeast {c : ℝ | ∀ t : ℝ, expectation (fun x => exp (t*x)) ≤ exp (c*t^2/2)} v ∧
      10.32333259 < v ∧ v < 10.32333260 := by
  simp only [expectation_second, expectation_exp]
  exact ⟨optimal, variance_enclosure⟩

end RSF.Rounded
