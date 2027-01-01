import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Real interpolation and linear evaluation in complex coordinates -/

namespace RSFBase

open Matrix Module
open scoped ComplexConjugate

variable {ι κ : Type*} [Fintype ι]

/-- Evaluating in the chosen integer basis agrees with applying each
ring homomorphism directly. -/
theorem mulVec_int_basis {R F : Type*} [Ring R] [CommRing F]
    (b : Basis ι ℤ R) (e : κ → R →+* F) (x : R) :
    (Matrix.of fun i j => e i (b j)) *ᵥ (fun j => (b.repr x j : F)) =
      fun i => e i x := by
  funext i
  have h := congrArg (e i) (b.sum_repr x)
  rw [map_sum] at h
  simp only [zsmul_eq_mul, map_mul, map_intCast] at h
  rw [mulVec, dotProduct]
  exact (Finset.sum_congr rfl fun j _ => mul_comm (e i (b j)) _).trans h

/-- A scaled linear evaluation splits two additive discrepancies exactly. -/
theorem mulVec_scaled_error (M : Matrix κ ι ℂ) {Δ : ℂ} (hΔ : Δ ≠ 0)
    (u μ η : ι → ℂ) (i : κ) :
    (M *ᵥ (μ + η)) i / Δ - (M *ᵥ u) i =
      (M *ᵥ (μ - Δ • u)) i / Δ + (M *ᵥ η) i / Δ := by
  rw [mulVec_add, mulVec_sub, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, add_div, sub_div, mul_div_cancel_left₀ _ hΔ, add_sub_right_comm]

/-- Conjugation of the output permutes the rows and conjugates the input. -/
theorem conj_mulVec_of_conj_rows (M : Matrix κ ι ℂ) (c : κ → κ)
    (hc : ∀ i j, conj (M i j) = M (c i) j) (u : ι → ℂ) (i : κ) :
    conj ((M *ᵥ u) i) = (M *ᵥ (fun j => conj (u j))) (c i) := by
  simp only [mulVec, dotProduct, map_sum, map_mul, hc]

/-- An invertible evaluation matrix with conjugate rows has real inverse
coordinates precisely for vectors respecting its row permutation. -/
theorem inv_mulVec_real_iff_of_conj_rows [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : IsUnit M.det) (c : ι → ι) (hs : Function.Surjective c)
    (hc : ∀ i j, conj (M i j) = M (c i) j) (y : ι → ℂ) :
    (∀ j, ((M⁻¹ *ᵥ y) j).im = 0) ↔ ∀ i, conj (y i) = y (c i) := by
  let u := M⁻¹ *ᵥ y
  have hy : M *ᵥ u = y := by
    dsimp only [u]
    rw [mulVec_mulVec, mul_nonsing_inv M hM, one_mulVec]
  constructor
  · intro hu i
    have he : (fun j => conj (u j)) = u := funext fun j => Complex.conj_eq_iff_im.mpr (hu j)
    have h := conj_mulVec_of_conj_rows M c hc u i
    rwa [he, hy] at h
  · intro hc' j
    have he : (fun j => conj (u j)) = u := by
      apply Matrix.mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det M).mpr hM)
      funext i
      obtain ⟨l, rfl⟩ := hs i
      rw [← conj_mulVec_of_conj_rows M c hc u l, hy]
      exact hc' l
    exact Complex.conj_eq_iff_im.mp (congrFun he j)

end RSFBase
