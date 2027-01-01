import Artifact.Support.Analysis.LaurentRound

/-! # Fixed-point enclosures for complex evaluation in a Laurent annulus

The list represents an integral numerator. The radius is an integer in the
same units. A false flag means the coefficient norm estimate was requested
outside its certified range. No conclusion is drawn in that case.
-/

namespace RSFBase.LaurentVector

structure Approx where
  lo : ℕ
  coeff : List ℤ
  err : ℕ
  ok : Bool

namespace Approx

def const (x : ℤ) (e : ℕ) : Approx := ⟨0, [x], e, true⟩

def plus (x y : Approx) : Approx :=
  let d := max x.lo y.lo
  ⟨d, add (pad (d - x.lo) x.coeff) (pad (d - y.lo) y.coeff), x.err + y.err, x.ok && y.ok⟩

def minus (x : Approx) : Approx := ⟨x.lo, smul (-1) x.coeff, x.err, x.ok⟩

def fits (d : ℕ) (a : List ℤ) : Bool := decide (d ≤ 512 ∧ a.length ≤ d + 513)

def prodError (x y : Approx) : ℕ :=
  x.err * (y.err + 2 * mass y.coeff) + 2 * mass x.coeff * y.err

def times (B : ℕ) (x y : Approx) : Approx :=
  let c := mul x.coeff y.coeff
  let d := x.lo + y.lo
  ⟨d, truncate B c, prodError x y / B + 1 + 2 * c.length,
    x.ok && y.ok && fits x.lo x.coeff && fits y.lo y.coeff && fits d c⟩

def Encloses (B : ℕ) (w : ℂ) (x : Approx) (u : ℂ) : Prop :=
  x.ok = true → ‖(B : ℂ) * u - eval x.lo x.coeff w‖ ≤ (x.err : ℝ)

variable {B : ℕ} {x y : Approx} {w u v : ℂ}

private theorem eval_pad_to {m n : ℕ} (h : m ≤ n) (a : List ℤ) (hw : w ≠ 0) :
    eval n (pad (n-m) a) w = eval m a w := by
  simpa only [Nat.add_sub_of_le h] using eval_pad m (n-m) a hw

theorem Encloses.plus (hw : w ≠ 0) (hx : x.Encloses B w u) (hy : y.Encloses B w v) :
    (x.plus y).Encloses B w (u+v) := by
  simp only [Encloses, Approx.plus, Bool.and_eq_true, eval_add, Nat.cast_add]
  rintro ⟨h₁, h₂⟩
  rw [eval_pad_to (le_max_left _ _) _ hw, eval_pad_to (le_max_right _ _) _ hw, mul_add,
    add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (hx h₁) (hy h₂))

theorem Encloses.minus (hx : x.Encloses B w u) : x.minus.Encloses B w (-u) := by
  intro hv
  simpa only [Approx.minus, eval_smul, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg,
    neg_sub_neg, norm_sub_rev] using (hx hv)

theorem Encloses.times (hB : 0 < B) (hw : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24)
    (hx : x.Encloses B w u) (hy : y.Encloses B w v) :
    (times B x y).Encloses B w (u*v) := by
  simp only [Encloses, Approx.times, Bool.and_eq_true, fits, decide_eq_true_eq]
  rintro ⟨⟨⟨⟨hx₀, hy₀⟩, hx₁, hx₂⟩, hy₁, hy₂⟩, hd, hl⟩
  have he := norm_mul_sub_centers (hx hx₀) (hy hy₀) (norm_eval_le_mass hx₁ hx₂ hw hi)
    (norm_eval_le_mass hy₁ hy₂ hw hi)
  have hr := norm_eval_truncate hB hd hl hw hi
  rw [eval_mul] at hr
  refine norm_scaled_product hB ?_ hr
  simpa only [prodError, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using he

/-- In the annulus, twice the input y is w minus the reciprocal of w. -/
def rotated (B : ℕ) : Approx := ⟨1, [-(B : ℤ), 0, B], 0, true⟩

theorem encloses_rotated (hw : w ≠ 0) : (rotated B).Encloses B w (2 * ((w-w⁻¹)/2)) := by
  intro _
  simp only [rotated, eval, horner, pow_one, Int.cast_neg, Int.cast_natCast, Int.cast_zero,
    Nat.cast_zero, norm_le_zero_iff]
  field_simp
  ring

theorem encloses_one (B : ℕ) (w : ℂ) : (const B 0).Encloses B w 1 := by
  simp [const, Encloses, eval, horner]

theorem encloses_zero (B : ℕ) (w : ℂ) : (const 0 0).Encloses B w 0 := by
  simp [const, Encloses, eval, horner]

theorem encloses_coeff {z : ℤ} {c : ℝ} (hB : 0 < B)
    (hc : |c - (z : ℝ) / B| ≤ 1 / (B : ℝ)) :
    (const z 1).Encloses B w (c : ℂ) := by
  have hpos : (0 : ℝ) < B := by positivity
  have he := mul_le_mul_of_nonneg_left hc hpos.le
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_sub,
    mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne'] at he
  intro _
  simpa [const, eval, horner, ← Complex.ofReal_natCast, ← Complex.ofReal_intCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real] using he

end Approx
end RSFBase.LaurentVector
