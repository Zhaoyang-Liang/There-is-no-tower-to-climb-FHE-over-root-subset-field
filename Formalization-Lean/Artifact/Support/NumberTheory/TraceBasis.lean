import Artifact.Support.NumberTheory.SquarefreeTrace
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! # Recognizing integral bases by mixed trace determinants -/

open Module Matrix
open scoped NumberField nonZeroDivisors

namespace RSFBase

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NumberField K]

/-- A family of algebraic integers is an integral basis if a family of
integral-valued trace functionals pairs with it with determinant ±1. -/
theorem integralBasis_of_trace_pairing (b : Basis ι ℚ K) (c : ι → K)
    (hb : ∀ i, IsIntegral ℤ (b i))
    (hc : ∀ x : K, IsIntegral ℤ x → ∀ i, ∃ t : ℤ,
      algebraMap ℤ ℚ t = Algebra.trace ℚ K (x * c i))
    (hdet : (Matrix.of fun i j => Algebra.trace ℚ K (b i * c j)).det = 1 ∨
      (Matrix.of fun i j => Algebra.trace ℚ K (b i * c j)).det = -1) :
    ∃ B : Basis ι ℤ (𝓞 K), ∀ i, (B i : K) = b i := by
  classical
  let B := (NumberField.RingOfIntegers.basis K).reindex
    ((NumberField.integralBasis K).indexEquiv b)
  let v : ι → 𝓞 K := fun i => ⟨b i, hb i⟩
  have hexp (i : ι) : ∑ t, B.toMatrix v t i • (B t : K) = b i := by
    have h := congrArg (algebraMap (𝓞 K) K) (B.sum_toMatrix_smul_self v i)
    rw [map_sum] at h
    simp only [map_zsmul] at h
    exact h
  choose a ha using (fun i j => hc (B i : K) (B i).isIntegral_coe j)
  let A := Matrix.of a
  have hmatrix : ((B.toMatrix v)ᵀ * A).map (algebraMap ℤ ℚ) =
      Matrix.of fun i j => Algebra.trace ℚ K (b i * c j) := by
    ext i j
    rw [Matrix.map_apply, Matrix.mul_apply, map_sum, Matrix.of_apply, ← hexp i,
      Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.transpose_apply, map_mul, show algebraMap ℤ ℚ (A t j) = _ from ha t j,
      smul_mul_assoc, map_zsmul, zsmul_eq_mul, eq_intCast]
  have hu : IsUnit ((B.toMatrix v)ᵀ * A).det := by
    rw [Int.isUnit_iff]
    rw [← hmatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
    simp only [eq_intCast] at hdet
    exact_mod_cast hdet
  rw [Matrix.det_mul, Matrix.det_transpose] at hu
  have h := (B.is_basis_iff_det (v := v)).mpr (by
    rw [Basis.det_apply]
    exact isUnit_of_mul_isUnit_left hu)
  refine ⟨Basis.mk h.1 h.2.ge, fun i => ?_⟩
  rw [Basis.mk_apply]
  rfl

private theorem det_divided_diagonal (J : Finset ι) (d : ℤ) :
    (Matrix.diagonal fun i => if i ∈ J then (d : ℚ)⁻¹ else 1).det =
      ((d : ℚ) ^ J.card)⁻¹ := by
  rw [Matrix.det_diagonal, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.prod_const, inv_pow]

/-- Dividing the specified trace functionals by d cancels a discriminant
of absolute value |d| to the power of the number of divided columns. -/
theorem integralBasis_of_divided_trace (b : Basis ι ℚ K) (J : Finset ι) (d : ℤ)
    (hd : d ≠ 0) (hb : ∀ i, IsIntegral ℤ (b i))
    (hc : ∀ x : K, IsIntegral ℤ x → ∀ i, ∃ t : ℤ,
      algebraMap ℤ ℚ t = Algebra.trace ℚ K
        (x * (if i ∈ J then b i / (d : K) else b i)))
    (hdisc : Algebra.discr ℚ b = (d : ℚ) ^ J.card ∨
      Algebra.discr ℚ b = -((d : ℚ) ^ J.card)) :
    ∃ B : Basis ι ℤ (𝓞 K), ∀ i, (B i : K) = b i := by
  let c : ι → K := fun i => if i ∈ J then b i / (d : K) else b i
  apply integralBasis_of_trace_pairing b c hb hc
  have hmatrix : (Matrix.of fun i j => Algebra.trace ℚ K (b i * c j)) =
      Algebra.traceMatrix ℚ b *
        Matrix.diagonal (fun j => if j ∈ J then (d : ℚ)⁻¹ else 1) := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_diagonal, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    by_cases hj : j ∈ J
    · simp only [c, hj, ↓reduceIte]
      have heq : b i * (b j / (d : K)) = (d : ℚ)⁻¹ • (b i * b j) := by
        rw [Algebra.smul_def, map_inv₀, map_intCast, ← mul_div_assoc, div_eq_mul_inv,
          mul_comm]
      rw [heq, map_smul, smul_eq_mul, mul_comm]
    · simp [c, hj]
  rw [hmatrix, Matrix.det_mul, det_divided_diagonal, ← Algebra.discr_def]
  have hne : (d : ℚ) ^ J.card ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr hd)
  rcases hdisc with h | h
  · exact Or.inl (by rw [h, mul_inv_cancel₀ hne])
  · exact Or.inr (by rw [h, neg_mul, mul_inv_cancel₀ hne])

/-- For squarefree d the mixed traces are integral whenever the selected
basis elements have their squares in d times the ring of integers. -/
theorem integralBasis_of_squarefree_discr (b : Basis ι ℚ K) (J : Finset ι) (d : ℤ)
    (hd : Squarefree d) (hb : ∀ i, IsIntegral ℤ (b i))
    (hJ : ∀ i ∈ J, IsIntegral ℤ (b i ^ 2 / (d : K)))
    (hdisc : Algebra.discr ℚ b = (d : ℚ) ^ J.card ∨
      Algebra.discr ℚ b = -((d : ℚ) ^ J.card)) :
    ∃ B : Basis ι ℤ (𝓞 K), ∀ i, (B i : K) = b i := by
  refine integralBasis_of_divided_trace b J d hd.ne_zero hb ?_ hdisc
  intro x hx i
  by_cases hi : i ∈ J
  · simpa only [hi, ↓reduceIte, mul_div_assoc] using
      trace_mul_div_integral hd x (b i) hx (hJ i hi)
  · simp only [hi, ↓reduceIte]
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (hx.mul (hb i)))

/-- The discriminant changes by a square when only a specified subset of
a family is divided by the same scalar. -/
theorem discr_divided_family (b : ι → K) (J : Finset ι) (c : ℤ) :
    Algebra.discr ℚ (fun i => if i ∈ J then b i / (c : K) else b i) =
      ((c : ℚ) ^ J.card)⁻¹ ^ 2 * Algebra.discr ℚ b := by
  let P := Matrix.diagonal (fun i => if i ∈ J then (c : ℚ)⁻¹ else 1)
  have heq : (fun i => if i ∈ J then b i / (c : K) else b i) =
      P.map (algebraMap ℚ K) *ᵥ b := by
    funext i
    dsimp only [P]
    rw [Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal]
    by_cases hi : i ∈ J <;> simp [hi, div_eq_mul_inv, mul_comm]
  rw [heq, Algebra.discr_of_matrix_mulVec, show P.det = _ from det_divided_diagonal J c]

/-- Dividing the selected elements of an integral rational basis by c
gives an integral basis, under a squarefree discriminant factorization and
the square-divisibility condition just on those elements. -/
theorem integralBasis_of_divided_order_basis (B : Basis ι ℚ K) (J : Finset ι)
    (c d : ℤ) (hc : c ≠ 0) (hd : Squarefree d)
    (hB : ∀ i, IsIntegral ℤ (B i))
    (hJ : ∀ i ∈ J, IsIntegral ℤ ((B i / (c : K)) ^ 2 / (d : K)))
    (hdisc : Algebra.discr ℚ B = ((c : ℚ) ^ 2 * d) ^ J.card ∨
      Algebra.discr ℚ B = -(((c : ℚ) ^ 2 * d) ^ J.card)) :
    ∃ E : Basis ι ℤ (𝓞 K), ∀ i, (E i : K) =
      if i ∈ J then B i / (c : K) else B i := by
  let w : ι → ℚ := fun i => if i ∈ J then (c : ℚ)⁻¹ else 1
  have hw : ∀ i, IsUnit (w i) := by
    intro i
    by_cases hi : i ∈ J <;> simp [w, hi, hc]
  let b := B.isUnitSMul hw
  have heq (i : ι) : b i = if i ∈ J then B i / (c : K) else B i := by
    rw [show b i = w i • B i from Basis.isUnitSMul_apply hw i, Algebra.smul_def]
    by_cases hi : i ∈ J <;> simp [w, hi, div_eq_mul_inv, mul_comm]
  have hbJ (i : ι) (hi : i ∈ J) : IsIntegral ℤ (b i ^ 2 / (d : K)) := by
    simpa only [heq, hi, ↓reduceIte] using hJ i hi
  have hb (i : ι) : IsIntegral ℤ (b i) := by
    by_cases hi : i ∈ J
    · apply IsIntegral.of_pow (n := 2) (by decide)
      have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd.ne_zero
      simpa only [div_mul_cancel₀ _ hdK] using (hbJ i hi).mul (isIntegral_intCast d)
    · simpa only [heq, hi, ↓reduceIte] using hB i
  have hdisc' : Algebra.discr ℚ b = (d : ℚ) ^ J.card ∨
      Algebra.discr ℚ b = -((d : ℚ) ^ J.card) := by
    rw [funext heq, discr_divided_family, inv_pow]
    have hcQ : ((c : ℚ) ^ 2) ^ J.card ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ (Int.cast_ne_zero.mpr hc))
    rcases hdisc with h | h
    · left
      rw [h, mul_pow, pow_right_comm, inv_mul_cancel_left₀ hcQ]
    · right
      rw [h, mul_neg, mul_pow, pow_right_comm, inv_mul_cancel_left₀ hcQ]
  obtain ⟨E, hE⟩ := integralBasis_of_squarefree_discr b J d hd hb hbJ hdisc'
  exact ⟨E, fun i => (hE i).trans (heq i)⟩

/-- The criterion for an integral basis of a full order in K. Here c is
a positive integer, and d is allowed to have either sign. -/
theorem integralBasis_of_divided_subalgebra_basis (A : Subalgebra ℤ K) [IsFractionRing A K]
    (B : Basis ι ℤ A) (J : Finset ι) {c : ℕ} {d : ℤ} (hc : 0 < c) (hd : Squarefree d)
    (hJ : ∀ i ∈ J, IsIntegral ℤ (((B i).val / (c : K)) ^ 2 / (d : K)))
    (hdisc : Algebra.discr ℤ B = ((c : ℤ) ^ 2 * d) ^ J.card) :
    ∃ E : Basis ι ℤ (𝓞 K), ∀ i, (E i : K) =
      if i ∈ J then (B i).val / (c : K) else (B i).val := by
  let _ : Module.Finite ℤ A := Module.Finite.of_basis B
  let b := B.localizationLocalization ℚ ℤ⁰ K
  have heq (i : ι) : b i = (B i).val := Basis.localizationLocalization_apply ℚ ℤ⁰ K B i
  have hb (i : ι) : IsIntegral ℤ (b i) := by
    rw [heq]
    exact (Algebra.IsIntegral.isIntegral (R := ℤ) (B i)).algebraMap (B := K)
  have hbJ (i : ι) (hi : i ∈ J) :
      IsIntegral ℤ ((b i / ((c : ℤ) : K)) ^ 2 / (d : K)) := by
    simpa only [heq, Int.cast_natCast] using hJ i hi
  have hdisc' : Algebra.discr ℚ b = (((c : ℤ) : ℚ) ^ 2 * d) ^ J.card := by
    rw [show Algebra.discr ℚ b = _ from
      Algebra.discr_localizationLocalization (Rₘ := ℚ) ℤ ℤ⁰ K B, hdisc]
    simp only [map_pow, map_mul, eq_intCast]
  simpa only [heq, Int.cast_natCast] using
    integralBasis_of_divided_order_basis b J c d (Int.natCast_ne_zero.mpr hc.ne')
      hd hb hbJ (Or.inl hdisc')

/-- Once the divided family is an integral basis, the square factor in the
order discriminant cancels. This step does not require squarefreeness. -/
theorem discr_eq_of_divided_subalgebra_basis (A : Subalgebra ℤ K) [IsFractionRing A K]
    (B : Basis ι ℤ A) (J : Finset ι) {c : ℕ} {d : ℤ} (hc : 0 < c)
    (hdisc : Algebra.discr ℤ B = ((c : ℤ) ^ 2 * d) ^ J.card)
    (E : Basis ι ℤ (𝓞 K))
    (hE : ∀ i, (E i : K) = if i ∈ J then (B i).val / (c : K) else (B i).val) :
    NumberField.discr K = d ^ J.card := by
  let _ : Module.Finite ℤ A := Module.Finite.of_basis B
  have heq : ⇑(E.localizationLocalization ℚ ℤ⁰ K) =
      fun i => if i ∈ J then B.localizationLocalization ℚ ℤ⁰ K i / ((c : ℤ) : K)
        else B.localizationLocalization ℚ ℤ⁰ K i := by
    funext i
    simp only [Basis.localizationLocalization_apply, Int.cast_natCast]
    exact hE i
  apply FaithfulSMul.algebraMap_injective ℤ ℚ
  rw [← NumberField.discr_eq_discr K E,
    ← Algebra.discr_localizationLocalization ℤ ℤ⁰ K, heq, discr_divided_family,
    Algebra.discr_localizationLocalization, hdisc]
  have hcQ : ((c : ℚ) ^ 2) ^ J.card ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc.ne'))
  simp only [map_pow, map_mul, eq_intCast, Int.cast_natCast]
  rw [inv_pow, mul_pow, pow_right_comm, inv_mul_cancel_left₀ hcQ]

end RSFBase
