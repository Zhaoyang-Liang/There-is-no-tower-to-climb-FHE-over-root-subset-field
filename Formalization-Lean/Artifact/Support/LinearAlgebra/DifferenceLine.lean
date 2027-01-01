import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Coefficients on a two-variable diagonal under multiplication by X_b − X_a -/

noncomputable section
namespace RSFBase

open MvPolynomial

variable {k : ℕ} {R : Type*} [CommRing R]

/-- Keep all exponents except a and b fixed and assign the two specified powers. -/
def lineExponent (D : Fin k →₀ ℕ) (a b : Fin k) (i j : ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun t => if a = t then i else if b = t then j else D t

theorem lineExponent_apply (D : Fin k →₀ ℕ) (a b : Fin k) (i j : ℕ) (t : Fin k) :
    lineExponent D a b i j t = if a = t then i else if b = t then j else D t := rfl

theorem lineExponent_self (D : Fin k →₀ ℕ) (a b : Fin k) :
    lineExponent D a b (D a) (D b) = D := by
  ext i
  rw [lineExponent_apply]
  split_ifs <;> subst_vars <;> rfl

variable (P : MvPolynomial (Fin k) R) (D : Fin k →₀ ℕ) (a b : Fin k) (d : ℕ)

/-- qᵢ, including zero extension at both ends of the line of total degree d. -/
def lineInput (i : ℤ) : R :=
  if 0 ≤ i ∧ i ≤ d then coeff (lineExponent D a b i.toNat (d-i.toNat)) P else 0

/-- rᵢ is on the corresponding line of total degree d+1. -/
def lineOutput (i : ℕ) : R :=
  coeff (lineExponent D a b i (d+1-i)) ((X b - X a) * P)

@[simp] theorem lineInput_neg_one : lineInput P D a b d (-1) = 0 := by
  simp [lineInput]

@[simp] theorem lineInput_end : lineInput P D a b d (d+1 : ℤ) = 0 := by
  simp [lineInput]

theorem lineInput_nat {i : ℕ} (hi : i ≤ d) :
    lineInput P D a b d i = coeff (lineExponent D a b i (d-i)) P := by
  rw [lineInput, ite_eq_left (by omega)]
  simp

variable {a b}

private theorem coeff_line_X_right (hab : a ≠ b) {i : ℕ} (hi : i ≤ d+1) :
    coeff (lineExponent D a b i (d+1-i)) (X b * P) = lineInput P D a b d i := by
  by_cases hi' : i ≤ d
  · rw [lineInput_nat _ _ _ _ _ hi']
    have he : lineExponent D a b i (d+1-i) =
        Finsupp.single b 1 + lineExponent D a b i (d-i) := by
      ext t
      simp only [lineExponent_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> grind
    rw [he, coeff_X_mul]
  · rw [coeff_X_mul', ite_eq_right, lineInput, ite_eq_right (by omega)]
    simp [Finsupp.mem_support_iff, lineExponent_apply, hab]
    omega

private theorem coeff_line_X_left {i : ℕ} (hi : i ≤ d+1) :
    coeff (lineExponent D a b i (d+1-i)) (X a * P) = lineInput P D a b d (i-1 : ℤ) := by
  cases i with
  | zero => simp [coeff_X_mul', Finsupp.mem_support_iff, lineExponent_apply]
  | succ i =>
    rw [Nat.cast_succ, add_sub_cancel_right, lineInput_nat _ _ _ _ _ (by omega)]
    have he : lineExponent D a b (i+1) (d+1-(i+1)) =
        Finsupp.single a 1 + lineExponent D a b i (d-i) := by
      ext t
      simp only [lineExponent_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    rw [he, coeff_X_mul]

/-- The forward difference holds at all d+2 positions, including both boundary terms. -/
theorem lineOutput_eq_difference (hab : a ≠ b) {i : ℕ} (hi : i ≤ d+1) :
    lineOutput P D a b d i = lineInput P D a b d i - lineInput P D a b d (i-1 : ℤ) := by
  rw [lineOutput, sub_mul, coeff_sub, coeff_line_X_right P D d hab hi, coeff_line_X_left P D d hi]

/-- Prefix summation along the output line recovers qᵢ. -/
theorem lineInput_eq_prefix (hab : a ≠ b) {i : ℕ} (hi : i ≤ d) :
    lineInput P D a b d i = ∑ j ∈ Finset.range (i+1), lineOutput P D a b d j := by
  let f := fun j : ℕ => lineInput P D a b d (j-1 : ℤ)
  symm
  calc
    _ = ∑ j ∈ Finset.range (i+1), (f (j+1) - f j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [lineOutput_eq_difference P D d hab (by have := Finset.mem_range.mp hj; omega)]
      simp [f]
    _ = _ := by rw [Finset.sum_range_sub]; simp [f]

end RSFBase
