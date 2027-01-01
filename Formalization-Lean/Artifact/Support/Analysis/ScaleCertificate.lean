import Artifact.Support.Analysis.EvalScale
import Artifact.Support.Analysis.RoundingStability

/-!
# Integer certificates for scales and public coefficients

Scale endpoints use a common 512-bit dyadic denominator. Each square-root
step is checked by two integer products. The ratio used to round a public
multiplier is then enclosed by rational endpoints, without division in
the Boolean checker.
-/

namespace RSFBase.EvalScale

def precision : ℕ := 2 ^ 512

theorem precision_pos : 0 < (precision : ℝ) := by unfold precision; positivity

structure Box where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def Box.Holds (b : Box) (x : ℝ) : Prop :=
  0 < b.lo ∧ (b.lo : ℝ) / precision ≤ x ∧ x ≤ (b.hi : ℝ) / precision

theorem Box.lower_pos {b : Box} {x : ℝ} (h : b.Holds x) :
    0 < (b.lo : ℝ) / precision := div_pos (Nat.cast_pos.mpr h.1) precision_pos

theorem Box.pos {b : Box} {x : ℝ} (h : b.Holds x) : 0 < x := (lower_pos h).trans_le h.2.1

theorem Box.hi_pos {b : Box} {x : ℝ} (h : b.Holds x) : 0 < b.hi := by
  have h' := (div_pos_iff_of_pos_right precision_pos).mp ((pos h).trans_le h.2.2)
  exact Nat.cast_pos.mp h'

def Box.step (b t : Box) (m p : ℕ) : Bool :=
  decide (0 < b.lo ∧ 0 < m ∧ 0 < p ∧
    b.lo ^ 2 * p ≤ t.lo * m * precision ∧ t.hi * m * precision ≤ b.hi ^ 2 * p)

theorem Box.holds_sqrt {b t : Box} {m p : ℕ} {y : ℝ}
    (ht : t.Holds y) (h : b.step t m p = true) :
    b.Holds (Real.sqrt (y * m / p)) := by
  obtain ⟨hb, hm, hp, hl, hu⟩ := of_decide_eq_true h
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hB := precision_pos
  have hl' : (b.lo : ℝ) ^ 2 * p ≤ (t.lo : ℝ) * m * precision := by exact_mod_cast hl
  have hu' : (t.hi : ℝ) * m * precision ≤ (b.hi : ℝ) ^ 2 * p := by exact_mod_cast hu
  refine ⟨hb, Real.le_sqrt_of_sq_le ?_, (Real.sqrt_le_iff).mpr
    ⟨div_nonneg (Nat.cast_nonneg _) hB.le, ?_⟩⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht.2.1 hm'.le) hp'.le)
    generalize (precision : ℝ) = B at hl' hB ⊢
    field_simp
    linarith
  · refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht.2.2 hm'.le) hp'.le) ?_
    generalize (precision : ℝ) = B at hu' hB ⊢
    field_simp
    linarith

def boxAt (bs : List Box) (i : ℕ) : Box := bs[i]?.getD ⟨0, 0⟩

def checkSchedule (a : Schedule) (bs : List Box) : Bool :=
  decide (a.moduli.length = 14 ∧ bs.length = 14 ∧ 0 < a.terminal ∧
    boxAt bs 13 = ⟨a.terminal * precision, a.terminal * precision⟩) &&
    (List.range 13).all fun i =>
      (boxAt bs i).step (boxAt bs (i + 1)) (a.modulus i) (a.modulus (i + 1))

theorem Schedule.scale_succ (a : Schedule) {h : ℕ} (hh : h < 13) :
    a.scale h = Real.sqrt (a.scale (h + 1) * a.modulus h / a.modulus (h + 1)) := by
  unfold scale
  rw [show 13 - h = 13 - (h + 1) + 1 by omega, backward,
    show 12 - (13 - (h + 1)) = h by omega,
    show 13 - (13 - (h + 1)) = h + 1 by omega]

theorem checkSchedule_sound {a : Schedule} {bs : List Box} (h : checkSchedule a bs = true)
    (i : ℕ) (hi : i ≤ 13) : (boxAt bs i).Holds (a.scale i) := by
  obtain ⟨h₀, hstep⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, _, hp, ht⟩ := of_decide_eq_true h₀
  induction hi using Nat.decreasingInduction with
  | self =>
    have hB := precision_pos
    rw [ht, Schedule.scale, Nat.sub_self, Schedule.backward]
    simp only [Box.Holds, Nat.cast_mul, mul_div_cancel_right₀ _ hB.ne', le_refl, and_true]
    exact Nat.mul_pos hp (Nat.cast_pos.mp hB)
  | of_succ i hi ih =>
    rw [a.scale_succ hi]
    exact Box.holds_sqrt ih ((List.all_eq_true.mp hstep) i (List.mem_range.mpr hi))

structure Endpoint where
  num : ℕ
  den : ℕ

noncomputable def Endpoint.value (p : Endpoint) : ℝ := (p.num : ℝ) / p.den

def sourceBox (bs : List Box) : Option ℕ → Box
  | none => ⟨precision, precision⟩
  | some j => boxAt bs j

def Weight.endpoints (bs : List Box) : Weight → Endpoint × Endpoint
  | .affine h j _ =>
    let a := boxAt bs (h - 1)
    let t := sourceBox bs j
    (⟨a.lo ^ 2, precision * t.hi⟩, ⟨a.hi ^ 2, precision * t.lo⟩)
  | .negativeTwo h => (⟨(boxAt bs h).lo, precision⟩, ⟨(boxAt bs h).hi, precision⟩)

def Weight.inRange : Weight → Bool
  | .affine h j _ => decide (1 ≤ h ∧ h ≤ 13 ∧ j.getD 0 < h)
  | .negativeTwo h => decide (1 ≤ h ∧ h ≤ 13)

private theorem endpoint_square (a t : ℕ) (ht : 0 < t) :
    (Endpoint.mk (a ^ 2) (precision * t)).value =
      ((a : ℝ) / precision) ^ 2 / ((t : ℝ) / precision) := by
  simp only [Endpoint.value, Nat.cast_mul, Nat.cast_pow]
  have hB := precision_pos
  generalize (precision : ℝ) = B at hB ⊢
  field_simp

theorem checkSchedule_ratio {a : Schedule} {bs : List Box} (ha : checkSchedule a bs = true)
    {w : Weight} (hw : w.inRange = true) :
    (w.endpoints bs).1.value ≤ w.ratio a ∧ w.ratio a ≤ (w.endpoints bs).2.value := by
  cases w with
  | negativeTwo h =>
    obtain ⟨_, hh⟩ := of_decide_eq_true hw
    exact (checkSchedule_sound ha h hh).2
  | affine h j n =>
    obtain ⟨_, hh, hj⟩ := of_decide_eq_true hw
    have hp := checkSchedule_sound ha (h - 1) (by omega)
    have hs : (sourceBox bs j).Holds (a.source j) := by
      cases j with
      | none =>
        have hB := precision_pos
        simp only [sourceBox, Schedule.source, Box.Holds, div_self hB.ne', le_refl, and_true]
        exact Nat.cast_pos.mp hB
      | some j =>
        change j < h at hj
        exact checkSchedule_sound ha j (by omega)
    simp only [Weight.endpoints, Weight.ratio, endpoint_square _ _ (Box.hi_pos hs),
      endpoint_square _ _ hs.1]
    exact ⟨div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (Box.lower_pos hp).le hp.2.1 _)
      (Box.pos hs) hs.2.2, div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (Box.pos hp).le hp.2.2 _)
        (Box.lower_pos hs) hs.2.1⟩

/-- At a rational endpoint p/q, check both strict nearest-integer inequalities
and the two weak inequalities for the dyadic effective coefficient. -/
def Endpoint.check (w : Weight) (b z : ℤ) (p : Endpoint) : Bool :=
  decide (0 < p.num ∧ 0 < p.den ∧
    (2 * b - 1) * 2 ^ 60 * p.den < 2 * w.numerator * p.num ∧
    2 * w.numerator * p.num < (2 * b + 1) * 2 ^ 60 * p.den ∧
    (z - 1) * p.num ≤ 2 ^ 256 * w.signed b * p.den ∧
    2 ^ 256 * w.signed b * p.den ≤ (z + 1) * p.num)

def Constraints (w : Weight) (b z : ℤ) (x : ℝ) : Prop :=
  0 < x ∧
  (2 * (b : ℝ) - 1) * 2 ^ 60 < 2 * w.numerator * x ∧
  2 * w.numerator * x < (2 * (b : ℝ) + 1) * 2 ^ 60 ∧
  ((z : ℝ) - 1) * x ≤ 2 ^ 256 * w.signed b ∧
  2 ^ 256 * w.signed b ≤ ((z : ℝ) + 1) * x

variable {w : Weight} {p : Endpoint} {b z : ℤ}

theorem Endpoint.check_sound (h : p.check w b z = true) : Constraints w b z p.value := by
  obtain ⟨hn, hd, hl, hu, h₁, h₂⟩ := of_decide_eq_true h
  have hpos : (0 : ℝ) < p.den := Nat.cast_pos.mpr hd
  unfold Constraints Endpoint.value
  refine ⟨div_pos (Nat.cast_pos.mpr hn) hpos, ?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, lt_div_iff₀ hpos]
    exact_mod_cast hl
  · rw [← mul_div_assoc, div_lt_iff₀ hpos]
    exact_mod_cast hu
  · rw [← mul_div_assoc, div_le_iff₀ hpos]
    exact_mod_cast h₁
  · rw [← mul_div_assoc, le_div_iff₀ hpos]
    exact_mod_cast h₂

/-- The cleared inequalities are linear in the positive ratio. Each holds
on the full interval whenever it holds at both ends, for either sign. -/
theorem Constraints.between {l x u : ℝ} (hl : Constraints w b z l)
    (hu : Constraints w b z u) (hx : l ≤ x ∧ x ≤ u) : Constraints w b z x := by
  have h (t : ℝ) : t * l ≤ t * x ∧ t * x ≤ t * u ∨ t * u ≤ t * x ∧ t * x ≤ t * l := by
    rcases le_total 0 t with ht | ht
    · exact Or.inl ⟨mul_le_mul_of_nonneg_left hx.1 ht, mul_le_mul_of_nonneg_left hx.2 ht⟩
    · exact Or.inr ⟨mul_le_mul_of_nonpos_left hx.2 ht, mul_le_mul_of_nonpos_left hx.1 ht⟩
  obtain ⟨hp, hl₁, hl₂, hl₃, hl₄⟩ := hl
  obtain ⟨_, hu₁, hu₂, hu₃, hu₄⟩ := hu
  refine ⟨hp.trans_le hx.1, ?_, ?_, ?_, ?_⟩
  · exact (h (2 * w.numerator)).elim (fun e => hl₁.trans_le e.1) (fun e => hu₁.trans_le e.1)
  · exact (h (2 * w.numerator)).elim (fun e => e.2.trans_lt hu₂) (fun e => e.2.trans_lt hl₂)
  · exact (h ((z : ℝ) - 1)).elim (fun e => e.2.trans hu₃) (fun e => e.2.trans hl₃)
  · exact (h ((z : ℝ) + 1)).elim (fun e => hl₄.trans e.1) (fun e => hu₄.trans e.1)

theorem Constraints.round {x : ℝ} (h : Constraints w b z x) :
    roundTiesToEven ((w.numerator : ℝ) / 2 ^ 60 * x) = b := by
  apply roundTiesToEven_eq_of_lt_half
  rw [abs_lt]
  constructor <;> linarith only [h.2.1, h.2.2.1]

theorem Constraints.approx {x : ℝ} (h : Constraints w b z x) :
    |(w.signed b : ℝ) / x - (z : ℝ) / 2 ^ 256| ≤ 1 / 2 ^ 256 := by
  have hG : (0 : ℝ) < 2 ^ 256 := by positivity
  have hl := (div_le_div_iff₀ hG h.1 (a := (z : ℝ) - 1) (c := (w.signed b : ℝ))).mpr
    (by rw [mul_comm _ ((2 : ℝ) ^ 256)]; exact h.2.2.2.1)
  have hu := (div_le_div_iff₀ h.1 hG (a := (w.signed b : ℝ)) (c := (z : ℝ) + 1)).mpr
    (by rw [mul_comm _ ((2 : ℝ) ^ 256)]; exact h.2.2.2.2)
  rw [abs_le, sub_div] at *
  constructor <;> linarith only [hl, hu]

def Weight.check (bs : List Box) (b z : ℤ) (w : Weight) : Bool :=
  w.inRange && (w.endpoints bs).1.check w b z && (w.endpoints bs).2.check w b z

theorem Weight.check_sound {a : Schedule} {bs : List Box} (ha : checkSchedule a bs = true)
    (h : w.check bs b z = true) :
    w.multiplier a = b ∧ |w.effective a - (z : ℝ) / 2 ^ 256| ≤ 1 / 2 ^ 256 := by
  obtain ⟨h₁, hu⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hr, hl⟩ := Bool.and_eq_true_iff.mp h₁
  have hs := (Endpoint.check_sound hl).between (Endpoint.check_sound hu)
    (checkSchedule_ratio ha hr)
  have he : w.multiplier a = b := hs.round
  exact ⟨he, by rw [effective, he]; exact hs.approx⟩

/-- Compare the public weights, integer rounding witnesses and dyadic
numerators in lockstep. Unequal lengths are rejected. -/
def checkWeights (bs : List Box) : List Weight → List ℤ → List ℤ → Bool
  | [], [], [] => true
  | w :: ws, b :: ms, z :: zs => w.check bs b z && checkWeights bs ws ms zs
  | _, _, _ => false

private theorem checkWeights_sound {a : Schedule} {bs : List Box} (ha : checkSchedule a bs = true)
    {ws : List Weight} {ms zs : List ℤ} (h : checkWeights bs ws ms zs = true) (i : ℕ) :
    ws[i]?.map (Weight.multiplier a) = ms[i]? ∧
    |(ws[i]?.map (Weight.effective a)).getD 0 - ((zs[i]?.getD 0 : ℤ) : ℝ) / 2 ^ 256| ≤
      1 / 2 ^ 256 := by
  induction ws generalizing ms zs i with
  | nil =>
    cases ms <;> cases zs <;> simp [checkWeights] at h ⊢
  | cons w ws ih =>
    cases ms with
    | nil => simp [checkWeights] at h
    | cons m ms =>
      cases zs with
      | nil => simp [checkWeights] at h
      | cons z zs =>
        obtain ⟨hw, ht⟩ := Bool.and_eq_true_iff.mp h
        cases i with
        | zero =>
          have he := Weight.check_sound ha hw
          exact ⟨congrArg some he.1, he.2⟩
        | succ i => exact ih ht i

/-- A successful check both fixes the integer multipliers and encloses
the true effective weights, for every natural-number lookup. -/
theorem effective_approx_of_check {a : Input} {bs : List Box} {ms : List ℤ}
    (ha : checkSchedule a.schedule bs = true)
    (hw : checkWeights bs a.weights ms a.approxValues = true) (i : ℕ) :
    |a.effective i - (a.approx i : ℝ) / 2 ^ 256| ≤ 1 / 2 ^ 256 :=
  (checkWeights_sound ha hw i).2

theorem multiplier_eq_of_check {a : Input} {bs : List Box} {ms : List ℤ}
    (ha : checkSchedule a.schedule bs = true)
    (hw : checkWeights bs a.weights ms a.approxValues = true) (i : ℕ) :
    a.weights[i]?.map (Weight.multiplier a.schedule) = ms[i]? :=
  (checkWeights_sound ha hw i).1

/-- Direct form of the separately rounded subtraction used after a square. -/
theorem effective_negativeTwo (a : Schedule) (h : ℕ) :
    (Weight.negativeTwo h).effective a =
      -(roundTiesToEven (2 * a.scale h) : ℝ) / a.scale h := by
  simp only [Weight.effective, Weight.multiplier, Weight.signed, Weight.ratio, Weight.numerator,
    Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ 60 ≠ 0)]

/-- Direct affine formula, with S_j = 1 at the constant source. -/
theorem effective_affine (a : Schedule) (h : ℕ) (j : Option ℕ) (n : ℤ) :
    (Weight.affine h j n).effective a =
      (roundTiesToEven ((n : ℝ) / 2 ^ 60 * a.scale (h - 1) ^ 2 / a.source j) : ℝ) *
        a.source j / a.scale (h - 1) ^ 2 := by
  simp only [Weight.effective, Weight.multiplier, Weight.signed, Weight.ratio, Weight.numerator,
    ← mul_div_assoc, div_div_eq_mul_div]

end RSFBase.EvalScale
