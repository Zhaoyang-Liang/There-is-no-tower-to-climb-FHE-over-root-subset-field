import Artifact.Support.Analysis.GaussianBounds

/-! # Integer certificates for the three-row Gram matrices

Root witnesses use denominator R. Each inner product is recomputed on
the B grid. Its defining identity and a lower bound for the denominator
are checked using integers before we use its value in a determinant.
-/

namespace RSF.RowCheck

def R : ℕ := 10 ^ 30
def B : ℕ := 10 ^ 16

def residual (m : ℕ) (a : GaussianInt) : GaussianInt :=
  a ^ m * R - a * ((R ^ m : ℕ) : GaussianInt) + 2 * ((R ^ (m + 1) : ℕ) : GaussianInt)

def nodeOK (m : ℕ) (a : GaussianInt) : Prop :=
  (R : ℤ)^2 ≤ a.norm ∧ a.norm ≤ (2 * (R : ℤ))^2 ∧
    ((10 ^ 20 : ℕ) : ℤ)^2 * (residual m a).norm ≤ ((R ^ (m + 1) : ℕ) : ℤ)^2

def apart (a b : GaussianInt) : Prop :=
  (R : ℤ)^2 ≤ 100^2 * (a - b).norm

def den (a b : GaussianInt) : GaussianInt := a * b - ((R ^ 2 : ℕ) : GaussianInt)

def num (a b : GaussianInt) : GaussianInt :=
  (a - 2 * R) * (b - 2 * R) - ((R ^ 2 : ℕ) : GaussianInt)

/-- Only a witness. The choice of the rounding convention here is immaterial. -/
def gram (a b : GaussianInt) : GaussianInt :=
  let d := den a b
  let u := num a b * star d
  ⟨(B * u.re) / d.norm, (B * u.im) / d.norm⟩

def entryOK (a b : GaussianInt) : Prop :=
  let c := gram a b
  c.norm ≤ (300 * (B : ℤ))^2 ∧
    ((R ^ 2 : ℕ) : ℤ)^2 ≤ ((10^5 : ℕ) : ℤ)^2 * (den a b).norm ∧
    ((10^12 : ℕ) : ℤ)^2 * (c * den a b - B * num a b).norm ≤ ((B * R^2 : ℕ) : ℤ)^2

def det3 (A : ℕ → ℕ → GaussianInt) (i j k : ℕ) : GaussianInt :=
  A i i * (A j j * A k k - A j k * A k j) -
  A i j * (A j i * A k k - A j k * A k i) +
  A i k * (A j i * A k j - A j j * A k i)

def detOK (s h : GaussianInt) : Prop :=
  10000 * (B : ℤ)^3 ≤ h.re ∧ 1000^2 * s.norm ≤ (331 * h.re)^2

instance (m : ℕ) (a : GaussianInt) : Decidable (nodeOK m a) := by unfold nodeOK; infer_instance
instance (a b : GaussianInt) : Decidable (apart a b) := by unfold apart; infer_instance
instance (a b : GaussianInt) : Decidable (entryOK a b) := by unfold entryOK; dsimp; infer_instance
instance (s h : GaussianInt) : Decidable (detOK s h) := by unfold detOK; infer_instance

end RSF.RowCheck
