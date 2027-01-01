import Artifact.Support.LinearAlgebra.RealPacking
import Artifact.Support.Analysis.PeriodicSine

/-! # Signed imaginary inputs and the two recovery weights

The Vandermonde factors for triples are anti-conjugate. Multiplication
by i turns them, and the reciprocal factors, into conjugate vectors.
-/

noncomputable section
namespace RSFBase
open scoped ComplexConjugate Real

variable {ι : Type*} {c : Equiv.Perm ι} {w δ u v : ι → ℂ}

/-- A diagonal factor with the extra sign from the alternating denominator. -/
def AntiConjVector (c : Equiv.Perm ι) (δ : ι → ℂ) : Prop := ∀ i, δ (c i) = -conj (δ i)

def signedWeightOne (D : ℝ) (δ : ι → ℂ) (i : ι) : ℂ := Complex.I * δ i / D

def signedWeightZero (D : ℝ) (w δ : ι → ℂ) (i : ι) : ℂ :=
  -w i * signedWeightOne D δ i

def recoveryWeight (δ : ι → ℂ) (i : ι) : ℂ :=
  Complex.I / (4 * (π : ℂ) * δ i)

theorem AntiConjVector.weightOne (hδ : AntiConjVector c δ) (D : ℝ) :
    ConjVector c (signedWeightOne D δ) := by
  intro i
  simp only [signedWeightOne, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
    hδ i, neg_mul, mul_neg]

theorem AntiConjVector.weightZero (hδ : AntiConjVector c δ) (hw : ConjVector c w) (D : ℝ) :
    ConjVector c (signedWeightZero D w δ) := by
  intro i
  rw [signedWeightZero, signedWeightZero, map_mul, map_neg, hw i, hδ.weightOne D i]

theorem AntiConjVector.recovery (hδ : AntiConjVector c δ) :
    ConjVector c (recoveryWeight δ) := by
  intro i
  simp only [recoveryWeight, map_div₀, map_mul, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, hδ i, mul_neg, div_neg, neg_div]

/-- The two linear combinations on the output of the forward transform. -/
def signedFirst (D : ℝ) (w δ u v : ι → ℂ) : ι → ℂ :=
  signedWeightOne D δ * u - signedWeightZero D w δ * v

def signedSecond (D : ℝ) (w δ u v : ι → ℂ) : ι → ℂ :=
  -(signedWeightZero D w δ * v + signedWeightOne D δ * u)

theorem conjVector_signed (hδ : AntiConjVector c δ) (hw : ConjVector c w)
    (hu : ConjVector c u) (hv : ConjVector c v) (D : ℝ) :
    ConjVector c (signedFirst D w δ u v) ∧ ConjVector c (signedSecond D w δ u v) := by
  have h₁ := (hδ.weightOne D).mul hu
  have h₀ := (hδ.weightZero hw D).mul hv
  refine ⟨h₁.sub h₀, fun i => ?_⟩
  rw [signedSecond, Pi.neg_apply, map_neg, (h₀.add h₁) i, Pi.neg_apply]

/-- At a representative, the first branch receives the positive imaginary input. -/
theorem signedFirst_apply {D : ℝ} (hD : D ≠ 0) (i : ι) (hw : w i = Complex.I)
    (x : ℝ) (he : δ i * (u i + Complex.I * v i) = (D : ℂ) * x) :
    signedFirst D w δ u v i = Complex.I * x := by
  simp only [signedFirst, signedWeightZero, signedWeightOne, Pi.sub_apply, Pi.mul_apply, hw]
  have hd : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  calc
    _ = Complex.I * (δ i * (u i + Complex.I * v i)) / D := by ring
    _ = _ := by rw [he, mul_left_comm, mul_div_cancel_left₀ _ hd]

/-- At the other index, the second branch receives the negative imaginary input. -/
theorem signedSecond_apply {D : ℝ} (hD : D ≠ 0) (i : ι) (hw : w i = -Complex.I)
    (x : ℝ) (he : δ i * (u i + Complex.I * v i) = (D : ℂ) * x) :
    signedSecond D w δ u v i = -Complex.I * x := by
  simp only [signedSecond, signedWeightZero, signedWeightOne, Pi.neg_apply, Pi.add_apply,
    Pi.mul_apply, hw]
  have hd : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  calc
    _ = -Complex.I * (δ i * (u i + Complex.I * v i)) / D := by ring
    _ = _ := by rw [he, mul_left_comm, mul_div_cancel_left₀ _ hd]

/-- The two forward outputs are (ia,−ia) and (ib,−ib) on every oriented pair. -/
theorem signed_pair {D : ℝ} (hD : D ≠ 0) (hδ : AntiConjVector c δ) (hw : ConjVector c w)
    (hu : ConjVector c u) (hv : ConjVector c v) (x : ι → ℝ)
    (he : ∀ i, δ i * (u i + Complex.I * v i) = (D : ℂ) * x i)
    (i : ι) (hi : w i = Complex.I) :
    let a := signedFirst D w δ u v
    let b := signedSecond D w δ u v
    (a i, a (c i)) = (Complex.I * x i, -Complex.I * x i) ∧
    (b i, b (c i)) = (Complex.I * x (c i), -Complex.I * x (c i)) := by
  have hc : w (c i) = -Complex.I := by rw [← hw i, hi, Complex.conj_I]
  obtain ⟨h₁, h₂⟩ := conjVector_signed hδ hw hu hv D
  have ha := signedFirst_apply hD i hi (x i) (he i)
  have hb := signedSecond_apply hD (c i) hc (x (c i)) (he (c i))
  have hb' := congrArg (starRingEnd ℂ) ((h₂ i).trans hb)
  simp only [starRingEnd_self_apply, map_mul, map_neg, Complex.conj_I, neg_neg,
    Complex.conj_ofReal] at hb'
  dsimp only
  rw [← h₁ i, ha, hb, hb', map_mul, Complex.conj_I, Complex.conj_ofReal]
  exact ⟨rfl, rfl⟩

/-- Exact exponential outputs on a signed input. -/
def signedExp (D : ℝ) (y : ι → ℂ) (i : ι) : ℂ :=
  Complex.exp (((2 * π * D : ℝ) : ℂ) * y i) - 1

theorem ConjVector.signedExp (hy : ConjVector c u) (D : ℝ) :
    ConjVector c (RSFBase.signedExp D u) := by
  intro i
  rw [RSFBase.signedExp, RSFBase.signedExp, map_sub, ← Complex.exp_conj,
    map_one, map_mul, Complex.conj_ofReal, hy i]

/-- The two vectors interpolated to real Schur coefficients in the inverse transform. -/
def recoveryZero (δ a b : ι → ℂ) : ι → ℂ := recoveryWeight δ * (b - a)

def recoveryOne (w δ a b : ι → ℂ) : ι → ℂ := w * recoveryWeight δ * (a + b)

theorem conjVector_recovery (hδ : AntiConjVector c δ) (hw : ConjVector c w)
    (ha : ConjVector c u) (hb : ConjVector c v) :
    ConjVector c (recoveryZero δ u v) ∧ ConjVector c (recoveryOne w δ u v) :=
  ⟨hδ.recovery.mul (hb.sub ha), (hw.mul hδ.recovery).mul (ha.add hb)⟩

private theorem recovery_expand (w δ a b : ι → ℂ) (i : ι) :
    δ i * (recoveryZero δ a b i + Complex.I * recoveryOne w δ a b i) =
      δ i * (recoveryWeight δ i *
        ((b i - a i) + Complex.I * w i * (a i + b i))) := by
  simp only [recoveryZero, recoveryOne, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  ring

/-- Exactly one of the two exponential outputs survives at each index. -/
theorem recovery_left (a b : ι → ℂ) (i : ι) (hδ : δ i ≠ 0) (hw : w i = Complex.I) :
    δ i * (recoveryZero δ a b i + Complex.I * recoveryOne w δ a b i) =
      -Complex.I * a i / ((2 * π : ℝ) : ℂ) := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [recovery_expand, hw, Complex.I_mul_I, recoveryWeight, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp
  ring

theorem recovery_right (a b : ι → ℂ) (i : ι) (hδ : δ i ≠ 0) (hw : w i = -Complex.I) :
    δ i * (recoveryZero δ a b i + Complex.I * recoveryOne w δ a b i) =
      Complex.I * b i / ((2 * π : ℝ) : ℂ) := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [recovery_expand, hw, mul_neg, Complex.I_mul_I, recoveryWeight, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  field_simp
  ring

end RSFBase
