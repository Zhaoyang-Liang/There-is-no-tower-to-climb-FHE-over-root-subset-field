import Artifact.Support.Probability.UniformTail.Normal

/-! # Rational tangent certificates for the comparison constant 1.34512 -/

noncomputable section
namespace RSFBase.UniformTail
open Real Finset

def upperK : ℝ := 1.85892437

theorem K_le : K ≤ upperK := by
  have hc : 0 < C := by norm_num [C]
  have hu : 0 < upperK := by norm_num [upperK]
  rw [K, ← le_div_iff₀' hc, sqrt_le_iff]
  refine ⟨by positivity, (div_le_iff₀ pi_pos).mpr ?_⟩
  have h := mul_le_mul_of_nonneg_left pi_gt_d20.le (sq_nonneg (upperK / C))
  norm_num [C, upperK] at h ⊢
  linarith

def slopeLine (r x : ℝ) := 1 - C + upperK * (D r + (x-r)*E r)

theorem cap_le_line {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) : cap x ≤ slopeLine r x :=
  add_le_add le_rfl (mul_le_mul K_le (tangent hx hr) (D_nonneg hx) (by unfold upperK; positivity))

def lineBound (r x : ℝ) :=
  1 - C + upperK * (areaPoly 14 (2/3) r +
    (x-r) * (if x ≤ r then altExp 13 (3*r^2/2) else altExp 14 (3*r^2/2)))

theorem line_le_bound {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : slopeLine r x ≤ lineBound r x := by
  have hu : D r ≤ areaPoly 14 (2/3) r := by
    have h := (gaussianArea_bounds 7 (by norm_num : (0:ℝ) ≤ 2/3) hr).2
    have he (u : ℝ) : u^2 / (2/3) = 3*u^2/2 := by ring
    simpa only [gaussianArea, he, D, E] using h
  unfold slopeLine lineBound
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hu ?_) (by unfold upperK; positivity))
  split
  next h => exact mul_le_mul_of_nonpos_left (altExp_bounds 6 (by positivity)).1 (sub_nonpos.mpr h)
  next h =>
    exact mul_le_mul_of_nonneg_left (altExp_bounds 7 (x := 3*r^2/2) (by positivity)).2
      (sub_nonneg.mpr (not_le.mp h).le)

theorem cap_chord {r a b p q : ℝ} (hr : 0 ≤ r)
    (ha : lineBound r a ≤ p) (hb : lineBound r b ≤ q) {x : ℝ} (hx : 0 ≤ x)
    (hl : a ≤ x) (hu : x ≤ b) (hab : a < b) :
    (b-a) * cap x ≤ (b-x)*p + (x-a)*q := by
  refine (mul_le_mul_of_nonneg_left (cap_le_line hr hx) (sub_pos.mpr hab).le).trans ?_
  have he : (b-a)*slopeLine r x = (b-x)*slopeLine r a + (x-a)*slopeLine r b := by
    unfold slopeLine
    ring
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left ((line_le_bound hr a).trans ha) (by linarith))
    (mul_le_mul_of_nonneg_left ((line_le_bound hr b).trans hb) (by linarith))

set_option maxHeartbeats 3000000 in
theorem chord_0 {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 3/4) :
    (3/4-0) * cap x ≤ (3/4-x)*(0) + (x-0)*(3/4) := by
  refine cap_chord (r := 642909/1000000) (by norm_num) ?_ ?_ (by linarith) hl hu (by norm_num)
  all_goals norm_num [lineBound, C, upperK, altExp, areaPoly, sum_range_succ, Nat.factorial]

set_option maxHeartbeats 3000000 in
theorem chord_1 {x : ℝ} (hl : 3/4 ≤ x) (hu : x ≤ 92/100) :
    (92/100-3/4) * cap x ≤ (92/100-x)*(3/4) + (x-3/4)*(855/1000) := by
  refine cap_chord (r := 85/100) (by norm_num) ?_ ?_ (by linarith) hl hu (by norm_num)
  all_goals norm_num [lineBound, C, upperK, altExp, areaPoly, sum_range_succ, Nat.factorial]

set_option maxHeartbeats 3000000 in
theorem chord_2 {x : ℝ} (hl : 92/100 ≤ x) (hu : x ≤ 1) :
    (1-92/100) * cap x ≤ (1-x)*(855/1000) + (x-92/100)*(888/1000) := by
  refine cap_chord (r := 1) (by norm_num) ?_ ?_ (by linarith) hl hu (by norm_num)
  all_goals norm_num [lineBound, C, upperK, altExp, areaPoly, sum_range_succ, Nat.factorial]

end RSFBase.UniformTail
