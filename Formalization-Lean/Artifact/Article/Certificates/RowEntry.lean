import Artifact.Article.Certificates.RowCheck
import Artifact.Article.Bases.GramResidual

/-! # Passing from integer entry certificates to complex Gram entries -/

namespace RSF.RowCheck
open RSFBase.GaussianBounds

private theorem scaled_nat_self {d : ℕ} (hd : 0 < d) : scaled (d : GaussianInt) d = 1 := by
  rw [scaled, map_natCast, div_self (Nat.cast_ne_zero.mpr hd.ne')]

private theorem scaled_two_mul_nat {d : ℕ} (hd : 0 < d) :
    scaled (2 * (d : GaussianInt)) d = 2 := by
  rw [scaled, GaussianInt.toComplex_mul, map_ofNat, map_natCast,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

/-- The denominator and numerator have two factors of the root scale. -/
theorem scaled_den (a b : GaussianInt) :
    scaled (den a b) (R ^ 2) = scaled a R * scaled b R - 1 := by
  have hR : 0 < R := by unfold R; positivity
  rw [den, scaled_sub, scaled_nat_self (pow_pos hR 2), sq, scaled_mul]

theorem scaled_num (a b : GaussianInt) :
    scaled (num a b) (R ^ 2) = (scaled a R - 2) * (scaled b R - 2) - 1 := by
  have hR : 0 < R := by unfold R; positivity
  rw [num, scaled_sub, scaled_nat_self (pow_pos hR 2), sq, scaled_mul,
    scaled_sub, scaled_sub, scaled_two_mul_nat hR]

/-- A checked integer entry is bounded by 300 and differs from the true Gram
entry by at most one millionth. The rounding rule used to find it is irrelevant. -/
theorem entry_close {m : ℕ} {a b : GaussianInt} {x y : ℂ} (h : entryOK a b)
    (hx : x ^ m - x + 2 = 0) (hy : y ^ m - y + 2 = 0)
    (hxa : ‖x - scaled a R‖ ≤ 1 / 10 ^ 18) (hyb : ‖y - scaled b R‖ ≤ 1 / 10 ^ 18)
    (ha : ‖scaled a R‖ ≤ 2) (hb : ‖scaled b R‖ ≤ 2) :
    ‖(∑ j : Fin m, x ^ j.val * y ^ j.val) - scaled (gram a b) B‖ ≤ 1 / 10 ^ 6 ∧
      ‖scaled (gram a b) B‖ ≤ 300 := by
  have hB : 0 < B := by unfold B; positivity
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨hc, hd, hr⟩ := h
  have h₁ : ‖scaled (gram a b) B‖ ≤ 300 := by
    have he := norm_scaled_le (x := gram a b) (p := 300) (q := 1) hB Nat.zero_lt_one
      (by simpa only [Nat.cast_one, one_pow, one_mul, Nat.cast_ofNat] using hc)
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using he
  have h₂ : 1 / 10 ^ 5 ≤ ‖scaled (den a b) (R ^ 2)‖ := by
    have he := le_norm_scaled (x := den a b) (p := 1) (q := 10 ^ 5)
      (pow_pos hR 2) (by positivity) (by simpa only [Nat.cast_one, one_mul] using hd)
    simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using he
  have h₃ : ‖scaled (gram a b * den a b - B * num a b) (B * R ^ 2)‖ ≤ 1 / 10 ^ 12 := by
    have he := norm_scaled_le (x := gram a b * den a b - B * num a b) (p := 1) (q := 10 ^ 12)
      (mul_pos hB (pow_pos hR 2)) (by positivity) (by simpa only [Nat.cast_one, one_mul] using hr)
    simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using he
  rw [scaled_den] at h₂
  rw [scaled_sub, scaled_mul, scaled_mul, scaled_nat_self hB, one_mul, scaled_den, scaled_num] at h₃
  exact ⟨gram_entry_close hx hy hxa hyb ha hb h₁ h₂ h₃, h₁⟩

end RSF.RowCheck
