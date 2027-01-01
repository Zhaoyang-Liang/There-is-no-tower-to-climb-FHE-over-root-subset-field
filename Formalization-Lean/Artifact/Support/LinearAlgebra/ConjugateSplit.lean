import Artifact.Support.LinearAlgebra.LocalDepth
import Artifact.Support.LinearAlgebra.RealInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! # Conjugate splitting of vectors and local linear maps -/

noncomputable section
namespace RSFBase
open Matrix
open scoped ComplexConjugate

variable {ι κ : Type*} {c : Equiv.Perm ι} {u v : ι → ℂ}

theorem ConjVector.add (hu : ConjVector c u) (hv : ConjVector c v) :
    ConjVector c (u + v) := by
  intro i
  rw [Pi.add_apply, map_add, hu i, hv i, Pi.add_apply]

theorem ConjVector.sub (hu : ConjVector c u) (hv : ConjVector c v) :
    ConjVector c (u - v) := by
  intro i
  rw [Pi.sub_apply, map_sub, hu i, hv i, Pi.sub_apply]

theorem ConjVector.mul (hu : ConjVector c u) (hv : ConjVector c v) :
    ConjVector c (u * v) := by
  intro i
  rw [Pi.mul_apply, map_mul, hu i, hv i, Pi.mul_apply]

/-- Projection onto the fixed real form of permutation followed by conjugation. -/
def splitPlus (c : Equiv.Perm ι) (x : ι → ℂ) (i : ι) : ℂ :=
  (x i + conj (x (c i))) / 2

/-- The second projection takes the difference and divides by 2i. -/
def splitMinus (c : Equiv.Perm ι) (x : ι → ℂ) (i : ι) : ℂ :=
  (x i - conj (x (c i))) / (2 * Complex.I)

theorem conjVector_splitPlus (hc : Function.Involutive c) (x : ι → ℂ) :
    ConjVector c (splitPlus c x) := by
  intro i
  simp only [splitPlus, map_div₀, map_add, starRingEnd_self_apply, map_ofNat, hc i, add_comm]

theorem conjVector_splitMinus (hc : Function.Involutive c) (x : ι → ℂ) :
    ConjVector c (splitMinus c x) := by
  intro i
  simp only [splitMinus, map_div₀, map_sub, starRingEnd_self_apply, map_mul, map_ofNat,
    Complex.conj_I, hc i, mul_neg, div_neg, ← neg_div, neg_sub]

theorem split_reconstruct (c : Equiv.Perm ι) (x : ι → ℂ) :
    splitPlus c x + Complex.I • splitMinus c x = x := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, splitPlus, splitMinus]
  field_simp [Complex.I_ne_zero]
  ring

/-- A decomposition into two conjugate-symmetric vectors is unique. -/
theorem split_unique (hc : Function.Involutive c) (hu : ConjVector c u)
    (hv : ConjVector c v) :
    splitPlus c (u + Complex.I • v) = u ∧ splitMinus c (u + Complex.I • v) = v := by
  constructor <;> funext i <;>
    simp only [splitPlus, splitMinus, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_mul, Complex.conj_I, hu (c i), hv (c i), hc i] <;>
    field_simp [Complex.I_ne_zero] <;> ring

/-- Real coefficients evaluate to the fixed real form when the rows are conjugate. -/
theorem conjVector_mulVec_real [Fintype κ] (S : Matrix ι κ ℂ)
    (hS : ∀ i j, conj (S i j) = S (c i) j) (x : κ → ℝ) :
    ConjVector c (S *ᵥ (fun j => (x j : ℂ))) := by
  intro i
  rw [conj_mulVec_of_conj_rows S c hS]
  simp only [Complex.conj_ofReal]

/-- Splitting the evaluated vector exactly evaluates the two real coefficient parts. -/
theorem split_mulVec_of_conj_rows [Fintype κ] (hc : Function.Involutive c)
    (S : Matrix ι κ ℂ) (hS : ∀ i j, conj (S i j) = S (c i) j) (x : κ → ℂ) :
    splitPlus c (S *ᵥ x) = S *ᵥ (fun j => ((x j).re : ℂ)) ∧
    splitMinus c (S *ᵥ x) = S *ᵥ (fun j => ((x j).im : ℂ)) := by
  have h := split_unique hc (conjVector_mulVec_real S hS (fun j => (x j).re))
    (conjVector_mulVec_real S hS (fun j => (x j).im))
  have he : (fun j => ((x j).re : ℂ)) + Complex.I • (fun j => ((x j).im : ℂ)) = x := by
    funext j
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Complex.re_add_im]
  rwa [← mulVec_smul, ← mulVec_add, he] at h

/-- Matrix splitting uses simultaneous conjugation of the two indices. -/
def splitMatrixPlus (c : Equiv.Perm ι) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (A i j + conj (A (c i) (c j))) / 2

def splitMatrixMinus (c : Equiv.Perm ι) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (A i j - conj (A (c i) (c j))) / (2 * Complex.I)

theorem conjMatrix_splitPlus (hc : Function.Involutive c) (A : Matrix ι ι ℂ) :
    ConjMatrix c (splitMatrixPlus c A) := by
  intro i j
  simp only [splitMatrixPlus, of_apply, map_div₀, map_add, starRingEnd_self_apply, map_ofNat,
    hc i, hc j, add_comm]

theorem conjMatrix_splitMinus (hc : Function.Involutive c) (A : Matrix ι ι ℂ) :
    ConjMatrix c (splitMatrixMinus c A) := by
  intro i j
  simp only [splitMatrixMinus, of_apply, map_div₀, map_sub, starRingEnd_self_apply, map_mul,
    map_ofNat, Complex.conj_I, hc i, hc j, mul_neg, div_neg, ← neg_div, neg_sub]

theorem splitMatrix_reconstruct (c : Equiv.Perm ι) (A : Matrix ι ι ℂ) :
    splitMatrixPlus c A + Complex.I • splitMatrixMinus c A = A := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, splitMatrixPlus, splitMatrixMinus, of_apply]
  field_simp [Complex.I_ne_zero]
  ring

/-- A conjugation-invariant support radius is preserved by both split blocks. -/
theorem splitMatrix_radius {d : ι → ι → ℕ} {r : ℕ} {A : Matrix ι ι ℂ}
    (hd : ∀ i j, d (c i) (c j) = d i j) (hA : MatrixRadiusLE d r A) :
    MatrixRadiusLE d r (splitMatrixPlus c A) ∧ MatrixRadiusLE d r (splitMatrixMinus c A) := by
  constructor <;> intro i j hij <;> by_contra h
  all_goals
    have h₁ : A i j = 0 := by_contra fun h' => h (hA i j h')
    have h₂ : A (c i) (c j) = 0 := by_contra fun h' => h ((hd i j) ▸ hA _ _ h')
    exact hij (by simp [splitMatrixPlus, splitMatrixMinus, h₁, h₂])

/-- The two blocks implement exactly the real and imaginary parts of a linear map. -/
theorem split_mulVec [Fintype ι] (hc : Function.Involutive c)
    (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    let B := splitMatrixPlus c A
    let C := splitMatrixMinus c A
    let p := splitPlus c x
    let q := splitMinus c x
    splitPlus c (A *ᵥ x) = B *ᵥ p - C *ᵥ q ∧
    splitMinus c (A *ᵥ x) = B *ᵥ q + C *ᵥ p := by
  intro B C p q
  have hB : ConjMatrix c B := conjMatrix_splitPlus hc A
  have hC : ConjMatrix c C := conjMatrix_splitMinus hc A
  have hp : ConjVector c p := conjVector_splitPlus hc x
  have hq : ConjVector c q := conjVector_splitMinus hc x
  have he : A *ᵥ x = B *ᵥ p - C *ᵥ q + Complex.I • (B *ᵥ q + C *ᵥ p) := by
    calc
      _ = (B + Complex.I • C) *ᵥ (p + Complex.I • q) := by
        rw [show B + Complex.I • C = A from splitMatrix_reconstruct c A,
          show p + Complex.I • q = x from split_reconstruct c x]
      _ = _ := by
        simp only [add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, smul_add,
          smul_smul, Complex.I_mul_I, neg_one_smul]
        abel
  rw [he]
  exact split_unique hc ((hB.mulVec hp).sub (hC.mulVec hq))
    ((hB.mulVec hq).add (hC.mulVec hp))

end RSFBase
