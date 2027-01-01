import Artifact.Article.Fields.RootBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Principal logarithm and angular sectors of the trinomial roots -/

noncomputable section
namespace RSF

open Complex
open scoped Real ComplexConjugate

/-- The center of the angular sector assigned to a root. -/
def sectorCenter (m : ℕ) (z : ℂ) : ℂ :=
  z / exp (log (2 - z) / m)

variable {m : ℕ} {z : ℂ} (hm : 2 ≤ m) (hev : Even m) (hz : z ^ m - z + 2 = 0)

include hm hev hz in
theorem root_shift_re_pos : 0 < (2 - z).re := by
  have h := (pow_le_pow_right₀ (norm_root_gt_one hz).le hm).trans_lt
    (root_pow_norm_lt_four hm hev hz)
  norm_num
  nlinarith [Complex.re_le_norm z, norm_nonneg z]

include hm hev hz in
theorem sectorCenter_pow : sectorCenter m z ^ m = -1 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h0 : 2 - z ≠ 0 := by
    have h := root_shift_re_pos hm hev hz
    rintro he
    simp [he] at h
  rw [sectorCenter, div_pow, ← exp_nat_mul, mul_div_cancel₀ _ hm0,
    exp_log h0, div_eq_iff h0]
  linear_combination hz

theorem root_exp_sector (m : ℕ) (z : ℂ) :
    z = sectorCenter m z * exp (log (2 - z) / m) :=
  (div_mul_cancel₀ _ (exp_ne_zero _)).symm

include hm hev hz in
theorem sectorCenter_arg :
    |arg (z / sectorCenter m z)| < π / (2 * m) := by
  have hn : z ≠ 0 := by
    have h := norm_root_gt_one hz
    rintro rfl
    norm_num at h
  have hπ : |arg (2 - z)| < π / 2 :=
    abs_arg_lt_pi_div_two_iff.mpr (Or.inl (root_shift_re_pos hm hev hz))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm1
  let v := log (2 - z) / m
  have hv : |v.im| < π / (2 * m) := by
    rw [show v = log (2 - z) / m from rfl, div_natCast_im, log_im, abs_div,
      abs_of_pos hm0, ← div_div]
    exact div_lt_div_of_pos_right hπ hm0
  have hvπ : |v.im| < π := hv.trans_le
    (div_le_self Real.pi_pos.le (by linarith))
  rw [sectorCenter, div_div_cancel₀ hn, ← log_im,
    log_exp (abs_lt.mp hvπ).1 (abs_lt.mp hvπ).2.le]
  exact hv

include hm hev hz in
theorem sectorCenter_conj : sectorCenter m (conj z) = conj (sectorCenter m z) := by
  have hπ : |arg (2 - z)| < π / 2 :=
    abs_arg_lt_pi_div_two_iff.mpr (Or.inl (root_shift_re_pos hm hev hz))
  have hne : arg (2 - z) ≠ π := ne_of_lt (by linarith [(abs_lt.mp hπ).2, Real.pi_pos])
  rw [sectorCenter, sectorCenter, map_div₀, ← exp_conj, map_div₀, ← log_conj _ hne,
    map_sub, map_ofNat, map_natCast]

/-- The paper's index is i+1, since Fin m starts at zero. -/
def indexedCenter {m : ℕ} (i : Fin m) : ℂ :=
  exp (((2 * (i.val : ℂ) + 1) * π * I) / m)

/-- All m-th roots of -1 occur at the listed angles, by reducing a logarithm modulo 2πi. -/
theorem exists_indexedCenter {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : w ^ m = -1) :
    ∃ i : Fin m, w = indexedCenter i := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmi : (0 : ℤ) < m := by exact_mod_cast hm
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp [hm.ne'] at hw
  have he : exp ((m : ℂ) * log w) = exp (π * I) := by
    rw [exp_nat_mul, exp_log hw0, hw, exp_pi_mul_I]
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp he
  have hr := Int.emod_nonneg k hmi.ne'
  let i : Fin m := ⟨(k % (m : ℤ)).toNat, (Int.toNat_lt hr).mpr (Int.emod_lt_of_pos k hmi)⟩
  have hki : (i.val : ℤ) + m * (k / (m : ℤ)) = k := by
    change ((k % (m : ℤ)).toNat : ℤ) + m * (k / (m : ℤ)) = k
    rw [Int.toNat_of_nonneg hr, Int.emod_add_mul_ediv]
  have hc : (k : ℂ) = (i.val : ℂ) + m * ((k / (m : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast hki.symm
  refine ⟨i, ?_⟩
  unfold indexedCenter
  rw [← exp_log hw0]
  apply exp_eq_exp_iff_exists_int.mpr
  refine ⟨k / (m : ℤ), ?_⟩
  rw [hc] at hk
  apply mul_left_cancel₀ hm0
  rw [hk, mul_add, mul_div_cancel₀ _ hm0]
  ring

include hm hev hz in
theorem exists_root_sector :
    ∃ i : Fin m, z = indexedCenter i * exp (log (2 - z) / m) ∧
      |arg (z / indexedCenter i)| < π / (2 * m) := by
  obtain ⟨i, hi⟩ := exists_indexedCenter (by omega : 0 < m) (sectorCenter_pow hm hev hz)
  exact ⟨i, hi ▸ root_exp_sector m z, hi ▸ sectorCenter_arg hm hev hz⟩

end RSF
