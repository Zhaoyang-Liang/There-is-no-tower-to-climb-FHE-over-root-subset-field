import Artifact.Support.LinearAlgebra.SignedPacking

/-! # Exact recovery of the period-one sine from signed exponentials -/

noncomputable section
namespace RSFBase
open Matrix
open scoped ComplexConjugate Real

/-- The positive branch gives the sine as real part and the cosine defect as imaginary part. -/
theorem exp_recovery_positive {D : ℝ} (hD : D ≠ 0) (x : ℝ) (h : ℤ) :
    -Complex.I * (Complex.exp (((2 * π * D : ℝ) : ℂ) *
      (Complex.I * (((x + h) / D : ℝ) : ℂ))) - 1) =
    (Real.sin (2 * π * x) : ℂ) + Complex.I * (1 - (Real.cos (2 * π * x) : ℂ)) := by
  have he : ((2 * π * D : ℝ) : ℂ) * (Complex.I * (((x + h) / D : ℝ) : ℂ)) =
      ((2 * π * (x + h) : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, ← mul_assoc, ← Complex.ofReal_mul, mul_assoc (2 * π),
      mul_div_cancel₀ _ hD]
  have hc : Real.cos (2 * π * (x + h)) = Real.cos (2 * π * x) := by
    rw [mul_add, mul_comm (2 * π) (h : ℝ), Real.cos_add_int_mul_two_pi]
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, sin_two_pi_add_int]
  ring_nf
  simp [Complex.I_sq]

/-- Conjugation gives the opposite sign of the imaginary part and the same real part. -/
theorem exp_recovery_negative {D : ℝ} (hD : D ≠ 0) (x : ℝ) (h : ℤ) :
    Complex.I * (Complex.exp (((2 * π * D : ℝ) : ℂ) *
      (-Complex.I * (((x + h) / D : ℝ) : ℂ))) - 1) =
    (Real.sin (2 * π * x) : ℂ) - Complex.I * (1 - (Real.cos (2 * π * x) : ℂ)) := by
  simpa only [map_mul, map_neg, map_sub, map_add, ← Complex.exp_conj, Complex.conj_I,
    neg_neg, map_one, Complex.conj_ofReal, sub_eq_add_neg, neg_mul] using
    congrArg (starRingEnd ℂ) (exp_recovery_positive hD x h)

variable {ι : Type*} {c : Equiv.Perm ι} {w δ u v : ι → ℂ}

/-- The scalar recovery identity at an arbitrary index, with either sign. -/
theorem signed_recovery_entry {D : ℝ} (hD : D ≠ 0) (x : ℝ) (h : ℤ) (i : ι)
    (hδ : δ i ≠ 0) (hw : w i = Complex.I ∨ w i = -Complex.I)
    (he : δ i * (u i + Complex.I * v i) = ((x + h : ℝ) : ℂ)) :
    let a := signedExp D (signedFirst D w δ u v)
    let b := signedExp D (signedSecond D w δ u v)
    (δ i * (recoveryZero δ a b i + Complex.I * recoveryOne w δ a b i)).re = scaledSin x := by
  have he' : δ i * (u i + Complex.I * v i) = (D : ℂ) * (((x + h) / D : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hD, he]
  dsimp only
  rcases hw with hw | hw
  · rw [recovery_left _ _ i hδ hw, signedExp, signedFirst_apply hD i hw _ he',
      exp_recovery_positive hD, Complex.div_ofReal_re]
    simp only [scaledSin, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.sub_im,
      Complex.one_im, Complex.ofReal_im, sub_zero, neg_zero, add_zero]
  · rw [recovery_right _ _ i hδ hw, signedExp, signedSecond_apply hD i hw _ he',
      exp_recovery_negative hD, Complex.div_ofReal_re]
    simp only [scaledSin, Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re, Complex.sub_im,
      Complex.one_im, Complex.ofReal_im, sub_zero, neg_zero]

variable [Fintype ι] [DecidableEq ι]

/-- An invertible interpolation matrix turns conjugate vectors into real coefficients. -/
theorem signed_interpolation (S : Matrix ι ι ℂ) (hs : IsUnit S.det)
    (hS : ∀ i j, conj (S i j) = S (c i) j)
    (hδ : AntiConjVector c δ) (hw : ConjVector c w)
    (hu : ConjVector c u) (hv : ConjVector c v) (D : ℝ) :
    let a := signedExp D (signedFirst D w δ u v)
    let b := signedExp D (signedSecond D w δ u v)
    let b₀ := S⁻¹ *ᵥ recoveryZero δ a b
    let b₁ := S⁻¹ *ᵥ recoveryOne w δ a b
    (∀ i, (b₀ i).im = 0) ∧ (∀ i, (b₁ i).im = 0) := by
  obtain ⟨h₀, h₁⟩ := conjVector_signed hδ hw hu hv D
  obtain ⟨ha, hb⟩ := conjVector_recovery hδ hw (h₀.signedExp D) (h₁.signedExp D)
  exact ⟨(inv_mulVec_real_iff_of_conj_rows S hs c c.surjective hS _).mpr ha,
    (inv_mulVec_real_iff_of_conj_rows S hs c c.surjective hS _).mpr hb⟩

omit [DecidableEq ι] in
/-- The last layer of the recovery computes just the real part using two real inputs. -/
theorem real_mulVec_reconstruct (A : Matrix ι ι ℂ) (x y : ι → ℂ)
    (hx : ∀ i, (x i).im = 0) (hy : ∀ i, (y i).im = 0) (i : ι) :
    ((A *ᵥ (x + Complex.I • y)) i).re =
      ((A.map Complex.re *ᵥ (fun j => (x j).re)) i -
       (A.map Complex.im *ᵥ (fun j => (y j).re)) i) := by
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.I_mul_re]
  simp only [mulVec, dotProduct, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    hx, hy, mul_zero, zero_add, sub_zero, Matrix.map_apply, ← sub_eq_add_neg]

/-- Exact signed packing and recovery for a factorization W = diag(δ) S.
The algorithm starts with U applied to the lifted real input and uses
only the real parts of W applied to the two interpolated outputs. -/
theorem signed_matrix_recovery (hc : Function.Involutive c)
    (hw : ConjVector c w) (hsg : ∀ i, w i = Complex.I ∨ w i = -Complex.I)
    (hδ : AntiConjVector c δ) (hδ₀ : ∀ i, δ i ≠ 0)
    (S W U : Matrix ι ι ℂ) (hs : IsUnit S.det)
    (hS : ∀ i j, conj (S i j) = S (c i) j)
    (hW : W = diagonal δ * S) (hWU : W * U = 1)
    {D : ℝ} (hD : D ≠ 0) (x : ι → ℝ) (h : ι → ℤ) :
    let z := U *ᵥ (fun i => ((x i + h i : ℝ) : ℂ))
    let p := S *ᵥ (fun i => ((z i).re : ℂ))
    let q := S *ᵥ (fun i => ((z i).im : ℂ))
    let a := signedExp D (signedFirst D w δ p q)
    let b := signedExp D (signedSecond D w δ p q)
    let b₀ := S⁻¹ *ᵥ recoveryZero δ a b
    let b₁ := S⁻¹ *ᵥ recoveryOne w δ a b
    (∀ i, (b₀ i).im = 0) ∧ (∀ i, (b₁ i).im = 0) ∧
    ∀ i, ((W *ᵥ (b₀ + Complex.I • b₁)) i).re = scaledSin (x i) ∧
      (W.map Complex.re *ᵥ (fun j => (b₀ j).re)) i -
      (W.map Complex.im *ᵥ (fun j => (b₁ j).re)) i = scaledSin (x i) := by
  intro z p q a b b₀ b₁
  have hp : ConjVector c p := conjVector_mulVec_real S hS _
  have hq : ConjVector c q := conjVector_mulVec_real S hS _
  have hb : (∀ i, (b₀ i).im = 0) ∧ (∀ i, (b₁ i).im = 0) :=
    signed_interpolation S hs hS hδ hw hp hq D
  have he : p + Complex.I • q = S *ᵥ z := by
    obtain ⟨h₁, h₂⟩ := split_mulVec_of_conj_rows hc S hS z
    exact (congrArg₂ (fun u v => u + Complex.I • v) h₁ h₂).symm.trans
      (split_reconstruct c (S *ᵥ z))
  have hz : W *ᵥ z = (fun i => ((x i + h i : ℝ) : ℂ)) := by
    unfold z
    rw [mulVec_mulVec, hWU, one_mulVec]
  rw [hW, ← mulVec_mulVec, ← he] at hz
  refine ⟨hb.1, hb.2, fun i => ?_⟩
  have hi := congrFun hz i
  rw [mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  have out : ((W *ᵥ (b₀ + Complex.I • b₁)) i).re = scaledSin (x i) := by
    have hb₀ : S *ᵥ b₀ = recoveryZero δ a b := by
      unfold b₀
      rw [mulVec_mulVec, mul_nonsing_inv _ hs, one_mulVec]
    have hb₁ : S *ᵥ b₁ = recoveryOne w δ a b := by
      unfold b₁
      rw [mulVec_mulVec, mul_nonsing_inv _ hs, one_mulVec]
    rw [hW, ← mulVec_mulVec, mulVec_diagonal, mulVec_add, mulVec_smul, hb₀, hb₁,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact signed_recovery_entry hD (x i) (h i) i (hδ₀ i) (hsg i) hi
  exact ⟨out, (real_mulVec_reconstruct W b₀ b₁ hb.1 hb.2 i).symm.trans out⟩

end RSFBase
