import Mathlib.Analysis.Complex.Basic

/-! # Finite integral Laurent series, starting at exponent −lo

The head of a coefficient list has the lowest exponent. The same representation
is used for exact integer operations and for integer numerators of fixed-point
approximations.
-/

namespace RSFBase.LaurentVector

/-- Polynomial evaluation in increasing degree order. -/
noncomputable def horner (w : ℂ) : List ℤ → ℂ
  | [] => 0
  | x :: xs => (x : ℂ) + w * horner w xs

/-- Interpret a list with the first term at degree −lo. -/
noncomputable def eval (lo : ℕ) (a : List ℤ) (w : ℂ) : ℂ :=
  (w⁻¹) ^ lo * horner w a

/-- Addition with implicit zero extension. -/
def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: add xs ys

def smul (c : ℤ) (a : List ℤ) : List ℤ := a.map (fun x => c * x)

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, b => add (smul x b) (0 :: mul xs b)

def pad (n : ℕ) (a : List ℤ) : List ℤ := List.replicate n 0 ++ a

def mass (a : List ℤ) : ℕ := (a.map Int.natAbs).sum

private theorem horner_add (w : ℂ) (a b : List ℤ) :
    horner w (add a b) = horner w a + horner w b := by
  induction a generalizing b with
  | nil => simp [add, horner]
  | cons x xs ih =>
    cases b with
    | nil => simp [add, horner]
    | cons y ys =>
      rw [add, horner, horner, horner, ih, Int.cast_add, mul_add, add_add_add_comm]

private theorem horner_smul (w : ℂ) (c : ℤ) (a : List ℤ) :
    horner w (smul c a) = (c : ℂ) * horner w a := by
  induction a with
  | nil => simp [smul, horner]
  | cons x xs ih =>
    change horner w (c * x :: smul c xs) = _
    rw [horner, horner, Int.cast_mul, ih, mul_add, mul_left_comm w]

private theorem horner_mul (w : ℂ) (a b : List ℤ) :
    horner w (mul a b) = horner w a * horner w b := by
  induction a with
  | nil => simp [mul, horner]
  | cons x xs ih =>
    rw [mul, horner_add, horner_smul, horner, horner, ih, Int.cast_zero, zero_add,
      add_mul, mul_assoc]

theorem eval_add (d : ℕ) (a b : List ℤ) (w : ℂ) :
    eval d (add a b) w = eval d a w + eval d b w := by
  rw [eval, horner_add, mul_add]
  rfl

theorem eval_smul (d : ℕ) (c : ℤ) (a : List ℤ) (w : ℂ) :
    eval d (smul c a) w = (c : ℂ) * eval d a w := by
  rw [eval, eval, horner_smul, mul_left_comm]

theorem eval_mul (d e : ℕ) (a b : List ℤ) (w : ℂ) :
    eval (d + e) (mul a b) w = eval d a w * eval e b w := by
  rw [eval, eval, eval, horner_mul, pow_add, mul_mul_mul_comm]

theorem eval_cons_zero (d : ℕ) (a : List ℤ) {w : ℂ} (hw : w ≠ 0) :
    eval (d + 1) (0 :: a) w = eval d a w := by
  rw [eval, eval, horner, Int.cast_zero, zero_add, pow_succ, mul_assoc,
    ← mul_assoc w⁻¹ w, inv_mul_cancel₀ hw, one_mul]

theorem eval_pad (d n : ℕ) (a : List ℤ) {w : ℂ} (hw : w ≠ 0) :
    eval (d + n) (pad n a) w = eval d a w := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    rw [pad, List.replicate_succ, List.cons_append, Nat.add_succ, eval_cons_zero _ _ hw]
    exact ih

end RSFBase.LaurentVector
