import Artifact.Support.LinearAlgebra.SignedRecovery

/-! # Unpacking arbitrary conjugate-compatible branch outputs -/

noncomputable section
namespace RSFBase
open Matrix
open scoped ComplexConjugate Real

variable {ι : Type*} {c : Equiv.Perm ι}

/-- Complete one independent output at each index to a pair of conjugate vectors.
The positive indices specify the first branch and the negative indices the second. -/
def conjugateBranches (c : Equiv.Perm ι) (ε : ι → ℝ) (r : ι → ℂ) : (ι → ℂ) × (ι → ℂ) :=
  (fun i => if ε i = 1 then r i else conj (r (c i)),
   fun i => if ε i = 1 then conj (r (c i)) else r i)

theorem conjugateBranches_selected (c : Equiv.Perm ι) (ε : ι → ℝ) (r : ι → ℂ) (i : ι) :
    (if ε i = 1 then (conjugateBranches c ε r).1 i else (conjugateBranches c ε r).2 i) = r i := by
  by_cases hi : ε i = 1 <;> simp [conjugateBranches, hi]

theorem conjVector_conjugateBranches (hc : Function.Involutive c) {ε : ι → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hcε : ∀ i, ε (c i) = -ε i) (r : ι → ℂ) :
    ConjVector c (conjugateBranches c ε r).1 ∧ ConjVector c (conjugateBranches c ε r).2 := by
  constructor <;> intro i <;> rcases hε i with hi | hi <;>
    norm_num [conjugateBranches, hcε i, hc i, hi]

variable [Fintype ι] [DecidableEq ι] {w δ a b : ι → ℂ}

/-- The real-only last layer after diagonal weighting and inverse interpolation. -/
def unpackRealOutput (S W : Matrix ι ι ℂ) (w δ a b : ι → ℂ) : ι → ℝ :=
  let b₀ := S⁻¹ *ᵥ recoveryZero δ a b
  let b₁ := S⁻¹ *ᵥ recoveryOne w δ a b
  (W.map Complex.re *ᵥ fun j => (b₀ j).re) - (W.map Complex.im *ᵥ fun j => (b₁ j).re)

/-- The inverse interpolation and the last matrix remove the diagonal factors.
No assumption on the functions producing either branch is necessary. -/
theorem unpack_real_output (hw : ConjVector c w) (hδ : AntiConjVector c δ)
    (hδ₀ : ∀ i, δ i ≠ 0) (S W : Matrix ι ι ℂ) (hs : IsUnit S.det)
    (hS : ∀ i j, conj (S i j) = S (c i) j) (hW : W = diagonal δ * S)
    (ha : ConjVector c a) (hb : ConjVector c b)
    (i : ι) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hi : w i = (ε : ℂ) * Complex.I) :
    unpackRealOutput S W w δ a b i =
      (-(ε : ℂ) * Complex.I * (if ε = 1 then a i else b i)).re / (2 * π) := by
  let b₀ := S⁻¹ *ᵥ recoveryZero δ a b
  let b₁ := S⁻¹ *ᵥ recoveryOne w δ a b
  obtain ⟨ha', hb'⟩ := conjVector_recovery hδ hw ha hb
  have hr₀ : ∀ j, (b₀ j).im = 0 :=
    (inv_mulVec_real_iff_of_conj_rows S hs c c.surjective hS _).mpr ha'
  have hr₁ : ∀ j, (b₁ j).im = 0 :=
    (inv_mulVec_real_iff_of_conj_rows S hs c c.surjective hS _).mpr hb'
  have h₀ : S *ᵥ b₀ = recoveryZero δ a b := by
    unfold b₀
    rw [mulVec_mulVec, mul_nonsing_inv _ hs, one_mulVec]
  have h₁ : S *ᵥ b₁ = recoveryOne w δ a b := by
    unfold b₁
    rw [mulVec_mulVec, mul_nonsing_inv _ hs, one_mulVec]
  change (W.map Complex.re *ᵥ fun j => (b₀ j).re) i -
    (W.map Complex.im *ᵥ fun j => (b₁ j).re) i = _
  rw [← real_mulVec_reconstruct W b₀ b₁ hr₀ hr₁, hW, ← mulVec_mulVec,
    mulVec_diagonal, mulVec_add, mulVec_smul, h₀, h₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hε with rfl | rfl
  · simp only [Complex.ofReal_one, one_mul] at hi
    rw [recovery_left a b i (hδ₀ i) hi, Complex.div_ofReal_re]
    simp
  · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at hi
    rw [recovery_right a b i (hδ₀ i) hi, Complex.div_ofReal_re]
    norm_num

end RSFBase
