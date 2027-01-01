import Artifact.Support.Analysis.LaurentMass

/-! # Coefficientwise division of finite integral Laurent series -/

namespace RSFBase.LaurentVector

def truncate (B : ℕ) (a : List ℤ) : List ℤ := a.map (fun x => x / (B : ℤ))

def remainder (B : ℕ) (a : List ℤ) : List ℤ := a.map (fun x => x % (B : ℤ))

theorem decompose (B : ℕ) (a : List ℤ) :
    add (remainder B a) (smul B (truncate B a)) = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change add (x % B :: remainder B xs) (((B : ℤ) * (x / B)) :: smul B (truncate B xs)) = _
    rw [add, ih, Int.emod_add_mul_ediv]

theorem remainder_mass {B : ℕ} (hB : 0 < B) (a : List ℤ) :
    mass (remainder B a) ≤ a.length * B := by
  induction a with
  | nil => simp [mass, remainder]
  | cons x xs ih =>
    have h : (x % B : ℤ).natAbs ≤ B := by
      have hp : (0 : ℤ) < B := by exact_mod_cast hB
      have h₁ := Int.emod_lt_of_pos x hp
      have h₂ := Int.emod_nonneg x hp.ne'
      omega
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    change (x % B : ℤ).natAbs + mass (remainder B xs) ≤ _
    exact Nat.add_le_add h ih

theorem norm_eval_truncate {d B : ℕ} {w : ℂ} {a : List ℤ}
    (hB : 0 < B) (hd : d ≤ 512) (ha : a.length ≤ d + 513)
    (hw : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hwi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24) :
    ‖eval d a w - (B : ℂ) * eval d (truncate B a) w‖ ≤ (2 : ℝ) * a.length * B := by
  have he := congrArg (fun t => eval d t w) (decompose B a)
  simp only [eval_add, eval_smul, Int.cast_natCast] at he
  rw [← he, add_sub_cancel_right]
  have hr : (remainder B a).length ≤ d + 513 := by simpa [remainder] using ha
  refine (norm_eval_le_mass hd hr hw hwi).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast remainder_mass hB a) (by norm_num)

/-- Absolute error for a product given the two complex centers. -/
theorem norm_mul_sub_centers {x y u v : ℂ} {e f U V : ℝ}
    (hx : ‖x - u‖ ≤ e) (hy : ‖y - v‖ ≤ f) (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) :
    ‖x*y - u*v‖ ≤ e * (f + V) + U * f := by
  have hy' : ‖y‖ ≤ f + V := by
    simpa only [sub_add_cancel] using (norm_add_le (y - v) v).trans (add_le_add hy hv)
  rw [show x*y-u*v=(x-u)*y+u*(y-v) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul hx hy' (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul hu hy (norm_nonneg _) ((norm_nonneg _).trans hu))

/-- Combine a scaled product discrepancy with the rounding of the product coefficients. -/
theorem norm_scaled_product {B E N : ℕ} (hB : 0 < B) {x y u v a : ℂ}
    (hp : ‖(B : ℂ)*x * (B*y) - u*v‖ ≤ E)
    (hr : ‖u*v - (B : ℂ)*a‖ ≤ (2 : ℝ) * N * B) :
    ‖(B : ℂ)*(x*y) - a‖ ≤ ((E / B + 1 + 2 * N : ℕ) : ℝ) := by
  have hd : E ≤ B * (E / B + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div E B
    have := Nat.mod_lt E hB
    omega
  have hd' : (E : ℝ) ≤ (B : ℝ) * ((E / B + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hB : (0 : ℝ) < B)
  rw [← Complex.norm_natCast B, ← norm_mul, Complex.norm_natCast]
  rw [show (B : ℂ)*(B*(x*y)-a) = (B*x*(B*y)-u*v)+(u*v-B*a) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (hp.trans hd') hr).trans ?_)
  push_cast
  exact le_of_eq (by ring)

end RSFBase.LaurentVector
