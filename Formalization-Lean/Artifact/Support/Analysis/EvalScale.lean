import Artifact.Support.Analysis.RoundTiesToEven

/-! # Exact public-data model for scaled affine coefficients -/

namespace RSFBase.EvalScale

/-- Moduli M₀, …, M₁₃ in forward order, and the final scale S₁₃. -/
structure Schedule where
  moduli : List ℕ
  terminal : ℕ

/-- Input numerators use denominator 2⁶⁰. A constant source has scale one.
The separate subtraction of two is rounded at the output scale. -/
inductive Weight where
  | affine (h : ℕ) (source : Option ℕ) (num : ℤ)
  | negativeTwo (h : ℕ)
  deriving Repr, DecidableEq

/-- Numerical graph. An affine term stores (input wire, weight ID).
A product stores (left, right, negate). A dot can add a post wire or a
separately rounded signed constant from the weight table. -/
inductive Op where
  | affine (dst h : ℕ) (terms : List (ℕ × ℕ)) (anchor : Option ℕ)
  | dot (dst h : ℕ) (terms : List (ℕ × ℕ × Bool)) (post sub : Option ℕ)
  deriving Repr, DecidableEq

structure Input where
  schedule : Schedule
  weights : List Weight
  graph : List Op
  approxValues : List ℤ

/-- The signed numerator on the 2⁻²⁵⁶ grid. IDs start at zero. -/
def Input.approx (a : Input) (i : ℕ) : ℤ := a.approxValues[i]?.getD 0

def Schedule.modulus (a : Schedule) (h : ℕ) : ℕ := a.moduli[h]?.getD 0

noncomputable section

/-- Traverse the actual square-root recurrence backwards from S₁₃. -/
def Schedule.backward (a : Schedule) : ℕ → ℝ
  | 0 => a.terminal
  | t + 1 => Real.sqrt (a.backward t * a.modulus (12 - t) / a.modulus (13 - t))

def Schedule.scale (a : Schedule) (h : ℕ) : ℝ := a.backward (13 - h)

def Schedule.source (a : Schedule) : Option ℕ → ℝ
  | none => 1
  | some j => a.scale j

def Weight.numerator : Weight → ℤ
  | .affine _ _ n => n
  | .negativeTwo _ => 2 * 2 ^ 60

def Weight.ratio (a : Schedule) : Weight → ℝ
  | .affine h j _ => a.scale (h - 1) ^ 2 / a.source j
  | .negativeTwo h => a.scale h

def Weight.signed (w : Weight) (b : ℤ) : ℤ :=
  match w with
  | .affine .. => b
  | .negativeTwo _ => -b

def Weight.multiplier (a : Schedule) (w : Weight) : ℤ :=
  roundTiesToEven ((w.numerator : ℝ) / 2 ^ 60 * w.ratio a)

def Weight.effective (a : Schedule) (w : Weight) : ℝ :=
  (w.signed (w.multiplier a) : ℝ) / w.ratio a

def Input.effective (a : Input) (i : ℕ) : ℝ :=
  (a.weights[i]?.map (Weight.effective a.schedule)).getD 0

end
end RSFBase.EvalScale
