import Artifact.Support.NumberTheory.OrderDiscriminant
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Identifying the trace dual of an order by a norm criterion -/

noncomputable section

namespace RSFBase

open Module Matrix
open scoped nonZeroDivisors Pointwise

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- The trace dual of an integral order as a subset of its fraction field. -/
def orderTraceDual (A : Subalgebra ℤ K) : Set K :=
  { y | ∀ x : A, ∃ t : ℤ, algebraMap ℤ ℚ t = Algebra.trace ℚ K (x.val * y) }

/-- A rational vector is integral as soon as its image under a unimodular
integral matrix is integral. -/
theorem integral_coords_of_unimodular_mulVec (M : Matrix ι ι ℚ) (v : ι → ℚ)
    (hM : ∀ i j, ∃ t : ℤ, algebraMap ℤ ℚ t = M i j)
    (hdet : M.det = 1 ∨ M.det = -1)
    (hv : ∀ i, ∃ t : ℤ, algebraMap ℤ ℚ t = (M *ᵥ v) i) :
    ∀ i, ∃ t : ℤ, algebraMap ℤ ℚ t = v i := by
  choose a ha using hM
  let B := Matrix.of a
  have hB : B.map (algebraMap ℤ ℚ) = M := Matrix.ext ha
  have hu : IsUnit B.det := by
    rw [Int.isUnit_iff]
    rw [← hB, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
    simp only [eq_intCast] at hdet
    exact_mod_cast hdet
  choose t ht using hv
  have hw : (algebraMap ℤ ℚ) ∘ t = M *ᵥ v := funext ht
  intro i
  refine ⟨(B⁻¹ *ᵥ t) i, ?_⟩
  rw [RingHom.map_mulVec, hw, ← hB, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    Matrix.nonsing_inv_mul B hu, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

omit [FiniteDimensional ℚ K] in
/-- The matrix of the pairing (x,y) ↦ Tr(xy/ρ) is the trace matrix followed
by the matrix for multiplication by ρ⁻¹. -/
theorem scaled_trace_matrix (c : Basis ι ℚ K) (ρ : K) :
    (Matrix.of fun i j => Algebra.trace ℚ K (c i * c j / ρ)) =
      Algebra.traceMatrix ℚ c * Algebra.leftMulMatrix c ρ⁻¹ := by
  ext i j
  have hc : (fun a => Algebra.leftMulMatrix c ρ⁻¹ a j) = c.equivFun (ρ⁻¹ * c j) := by
    funext a
    exact Algebra.leftMulMatrix_eq_repr_mul c ρ⁻¹ a j
  change Algebra.trace ℚ K (c i * c j / ρ) =
    (Algebra.traceMatrix ℚ c *ᵥ (fun a => Algebra.leftMulMatrix c ρ⁻¹ a j)) i
  rw [hc, Algebra.traceMatrix_of_basis_mulVec]
  dsimp only
  rw [mul_assoc, mul_comm (c j) (c i), div_eq_inv_mul]

/-- Norm criterion for a principal trace dual. The trace hypothesis and
the norm identity suffice, even without separately assuming ρ belongs to A. -/
theorem orderTraceDual_eq_inv_smul (A : Subalgebra ℤ K) [IsFractionRing A K]
    (b : Basis ι ℤ A) (ρ : K) (hρ : ρ ≠ 0)
    (ht : ∀ x : A, ∃ t : ℤ, algebraMap ℤ ℚ t = Algebra.trace ℚ K (x.val / ρ))
    (hN : Algebra.norm ℚ ρ = (Algebra.discr ℤ b : ℚ) ∨
      Algebra.norm ℚ ρ = -(Algebra.discr ℤ b : ℚ)) :
    orderTraceDual A = ρ⁻¹ • (A : Set K) := by
  let _ : Module.Finite ℤ A := Module.Finite.of_basis b
  let c := b.localizationLocalization ℚ ℤ⁰ K
  have hc (i : ι) : c i = (b i).val := Basis.localizationLocalization_apply ℚ ℤ⁰ K b i
  let M := Algebra.traceMatrix ℚ c * Algebra.leftMulMatrix c ρ⁻¹
  have hM (i j : ι) : ∃ t : ℤ, algebraMap ℤ ℚ t = M i j := by
    unfold M
    rw [← scaled_trace_matrix, Matrix.of_apply, hc, hc]
    exact ht (b i * b j)
  have hdet : M.det = 1 ∨ M.det = -1 := by
    have hn : Algebra.norm ℚ ρ ≠ 0 := Algebra.norm_ne_zero_iff.mpr hρ
    have hd : Algebra.discr ℚ c = (Algebra.discr ℤ b : ℚ) :=
      Algebra.discr_localizationLocalization (Rₘ := ℚ) ℤ ℤ⁰ K b
    unfold M
    rw [Matrix.det_mul, ← Algebra.discr_def, ← Algebra.norm_eq_matrix_det, Algebra.norm_inv, hd]
    rcases hN with h | h
    · exact Or.inl (by rw [← h, mul_inv_cancel₀ hn])
    · have h' : (Algebra.discr ℤ b : ℚ) = -Algebra.norm ℚ ρ := by rw [h, neg_neg]
      exact Or.inr (by rw [h', neg_mul, mul_inv_cancel₀ hn])
  ext y
  rw [Set.mem_smul_set]
  constructor
  · intro hy
    have hv (i : ι) : ∃ t : ℤ, algebraMap ℤ ℚ t = (M *ᵥ c.repr (ρ * y)) i := by
      unfold M
      rw [← Matrix.mulVec_mulVec, Algebra.leftMulMatrix_mulVec_repr,
        inv_mul_cancel_left₀ hρ, ← Basis.equivFun_apply, Algebra.traceMatrix_of_basis_mulVec]
      dsimp only
      rw [hc, mul_comm]
      exact hy (b i)
    have hcoords := integral_coords_of_unimodular_mulVec M _ hM hdet hv
    refine ⟨ρ * y, ?_, inv_mul_cancel_left₀ hρ y⟩
    rw [← c.sum_repr (ρ * y)]
    apply A.sum_mem
    intro i _
    obtain ⟨n, hn⟩ := hcoords i
    rw [← hn, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, hc]
    exact A.mul_mem (A.algebraMap_mem n) (b i).property
  · rintro ⟨z, hz, rfl⟩ x
    rw [smul_eq_mul, mul_left_comm, ← div_eq_inv_mul]
    exact ht (x * ⟨z, hz⟩)

end RSFBase
