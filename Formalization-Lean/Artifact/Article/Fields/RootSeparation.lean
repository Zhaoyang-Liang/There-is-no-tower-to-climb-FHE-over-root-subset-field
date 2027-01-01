import Artifact.Support.Analysis.RootSeparation
import Artifact.Support.Analysis.PolarDistance
import Artifact.Article.Fields.RootLocations

/-! # Bounds on the separation of roots of the even trinomial -/

noncomputable section
namespace RSF
open RSFBase Complex
open scoped Real

variable {m k : ℕ} {z w : ℂ}

/-- The lower bound uses the geometric sum, so only the annular bound is needed. -/
theorem root_separation (hm : 2 ≤ m) (hz : z ^ m - z + 2 = 0)
    (hw : w ^ m - w + 2 = 0) (hne : z ≠ w) : 2 / (m : ℝ) ≤ ‖z - w‖ := by
  have e : z ^ m - z = w ^ m - w := add_right_cancel (hz.trans hw.symm)
  rcases le_total ‖z‖ ‖w‖ with h | h
  · exact power_sub_separation_of_norm_le hm (norm_root_gt_one hw).le h e hne
  · rw [norm_sub_rev]
    exact power_sub_separation_of_norm_le hm (norm_root_gt_one hz).le h e.symm hne.symm

theorem root_radius_spread (hm : 2 ≤ m) (hev : Even m) (hz : z ^ m - z + 2 = 0) :
    ‖z‖ - 1 ≤ 2 / (m : ℝ) := by
  have h4 := root_pow_norm_lt_four hm hev hz
  obtain ⟨n, hn⟩ := hev
  have hn2 : ‖z‖ ^ n ≤ 2 := by
    rw [hn, pow_add] at h4
    nlinarith
  have h := one_add_mul_le_pow (a := ‖z‖ - 1) (by linarith [norm_root_gt_one hz]) n
  rw [add_sub_cancel] at h
  have hmp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [le_div_iff₀ hmp, hn, Nat.cast_add]
  linarith

def sectorAngle (i : Fin m) : ℝ := (2 * (i.val : ℝ) + 1) * π / m

theorem indexedCenter_phase (i : Fin m) :
    indexedCenter i = exp (sectorAngle i * I) := by
  unfold sectorAngle indexedCenter
  push_cast
  rw [div_mul_eq_mul_div]

/-- The radial and angular coordinates in the sector of the i-th root. -/
theorem root_polar (hm : 2 ≤ m) (hev : Even m) (hz : z ^ m - z + 2 = 0)
    {i : Fin m} (hi : sectorCenter m z = indexedCenter i) :
    ∃ a : ℝ, |a| < π / (2 * m) ∧
      z = (‖z‖ : ℂ) * exp (((sectorAngle i + a : ℝ) : ℂ) * I) := by
  have h := sectorCenter_arg hm hev hz
  rw [hi, indexedCenter_phase] at h
  exact ⟨_, h, polar_at_center z (sectorAngle i)⟩

private theorem angle_gap (hm : 2 ≤ m) {i j : Fin m}
    (hij : i.val < j.val + k) (hji : j.val < i.val + k)
    {a b : ℝ} (ha : |a| < π / (2 * m)) (hb : |b| < π / (2 * m)) :
    |(sectorAngle i + a) - (sectorAngle j + b)| ≤ (2 * π * k) / m := by
  have hmp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have p : 0 < π := Real.pi_pos
  have hi : (i.val : ℝ) + 1 ≤ j.val + k := by exact_mod_cast hij
  have hj : (j.val : ℝ) + 1 ≤ i.val + k := by exact_mod_cast hji
  have hp := mul_le_mul_of_nonneg_right hi p.le
  have hq := mul_le_mul_of_nonneg_right hj p.le
  rw [abs_lt] at ha hb
  rcases ha with ⟨ha,ha'⟩
  rcases hb with ⟨hb,hb'⟩
  unfold sectorAngle
  rw [abs_le]
  constructor <;> field_simp at ha ha' hb hb' ⊢ <;> linarith

/-- Two indices belonging to any interval of length k give roots O(k/m) apart. -/
theorem root_local_diameter (hm : 2 ≤ m) (hev : Even m)
    (hz : z ^ m - z + 2 = 0) (hw : w ^ m - w + 2 = 0)
    {i j : Fin m} (hi : sectorCenter m z = indexedCenter i)
    (hj : sectorCenter m w = indexedCenter j)
    (hij : i.val < j.val + k) (hji : j.val < i.val + k) :
    ‖z - w‖ ≤ (2 + 4 * π * k) / m := by
  obtain ⟨a, ha, ea⟩ := root_polar hm hev hz hi
  obtain ⟨b, hb, eb⟩ := root_polar hm hev hw hj
  have hu := angle_gap hm hij hji ha hb
  have hr : |‖z‖ - ‖w‖| ≤ 2 / (m : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [root_radius_spread hm hev hz, root_radius_spread hm hev hw,
      norm_root_gt_one hz, norm_root_gt_one hw]
  have hmp : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hw2 : ‖w‖ ≤ 2 := by
    have h2 : 2 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hmp (by positivity)
    linarith [root_radius_spread hm hev hw]
  calc
    _ ≤ |‖z‖ - ‖w‖| + ‖w‖ * |(sectorAngle i + a) - (sectorAngle j + b)| := by
      conv_lhs => rw [ea, eb]
      exact polar_distance (norm_nonneg w) _ _
    _ ≤ 2 / (m : ℝ) + 2 * ((2 * π * k) / m) :=
      add_le_add hr (mul_le_mul hw2 hu (abs_nonneg _) (by norm_num))
    _ = _ := by ring

end RSF
