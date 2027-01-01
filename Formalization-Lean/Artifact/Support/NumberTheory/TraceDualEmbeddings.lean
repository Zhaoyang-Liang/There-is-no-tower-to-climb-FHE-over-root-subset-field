import Artifact.Support.NumberTheory.TraceDual
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Trace-dual embedding matrices and the real Euclidean dual -/

noncomputable section

namespace RSFBase
open Module Matrix
open scoped nonZeroDivisors Pointwise ComplexConjugate

variable {ι τ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
    [Field K] [CharZero K] [FiniteDimensional ℚ K]

variable (e : τ ≃ (K →ₐ[ℚ] ℂ))

/-- Rows are embeddings, columns are elements of a given family. -/
def embeddingMatrix (u : ι → K) : Matrix τ ι ℂ :=
  Matrix.of fun t i => e t (u i)

omit [Fintype ι] in
/-- The product of the transpose of the dual matrix with the original
matrix is the identity, for any trace-dual families. -/
theorem trace_dual_embeddings_mul (u v : ι → K)
    (hpair : ∀ i j, Algebra.trace ℚ K (v i * u j) = if i = j then 1 else 0) :
    (embeddingMatrix e v)ᵀ * embeddingMatrix e u = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ t, e t (v i) * e t (u j) = _
  simp_rw [← map_mul]
  rw [e.sum_comp (fun σ => σ (v i * u j)), ← trace_eq_sum_embeddings, hpair]
  simp

/-- Inverse formula when the row and column indices coincide. -/
theorem trace_dual_embeddings_inv (f : ι ≃ (K →ₐ[ℚ] ℂ)) (u v : ι → K)
    (hpair : ∀ i j, Algebra.trace ℚ K (v i * u j) = if i = j then 1 else 0) :
    (embeddingMatrix f u)⁻¹ = (embeddingMatrix f v)ᵀ :=
  Matrix.inv_eq_left_inv (trace_dual_embeddings_mul f u v hpair)

/-- An entry of the inverse matrix is obtained by evaluating the
corresponding element of the trace-dual family. -/
theorem trace_dual_embeddings_inv_apply (f : ι ≃ (K →ₐ[ℚ] ℂ)) (u v : ι → K)
    (hpair : ∀ i j, Algebra.trace ℚ K (v i * u j) = if i = j then 1 else 0) (i t : ι) :
    (embeddingMatrix f u)⁻¹ i t = f t (v i) := by
  rw [trace_dual_embeddings_inv f u v hpair]
  rfl

/-- The two inverse identities, allowing different types of row and column labels. -/
theorem traceDual_matrix_identities [DecidableEq τ] (u : Basis ι ℚ K) :
    (embeddingMatrix e u.traceDual)ᵀ * embeddingMatrix e u = 1 ∧
    embeddingMatrix e u * (embeddingMatrix e u.traceDual)ᵀ = 1 := by
  have hp (i j : ι) : Algebra.trace ℚ K (u.traceDual i * u j) = if i = j then 1 else 0 := by
    simp [u.trace_traceDual_mul, eq_comm]
  have h := trace_dual_embeddings_mul e u u.traceDual hp
  have hc : Fintype.card ι = Fintype.card τ := by
    rw [Fintype.card_congr e, AlgHom.card, finrank_eq_card_basis u]
  exact ⟨h, (Matrix.mul_eq_one_comm_of_card_eq ι τ ℂ hc).mp h⟩

/-- Conjugation on the labels induced by the enumerated complex embeddings. -/
def conjugateLabel (t : τ) : τ := e.symm ((starRingEnd ℂ).toRatAlgHom.comp (e t))

omit [Fintype τ] [FiniteDimensional ℚ K] in
theorem conjugateLabel_apply (t : τ) (x : K) : e (conjugateLabel e t) x = conj (e t x) := by
  rw [conjugateLabel, e.apply_symm_apply]
  rfl

omit [Fintype τ] [FiniteDimensional ℚ K] in
theorem conjugateLabel_involutive : Function.Involutive (conjugateLabel e) := by
  intro t
  apply e.injective
  ext x
  rw [conjugateLabel_apply, conjugateLabel_apply, Complex.conj_conj]

/-- The real embedding space H inside the complex coordinate space. -/
def embeddingRealSpace : Set (τ → ℂ) :=
  {z | ∀ t, z (conjugateLabel e t) = conj (z t)}

omit [Fintype τ] [FiniteDimensional ℚ K] in
theorem embeddings_mem_realSpace (x : K) :
    (fun t => e t x) ∈ embeddingRealSpace e := fun t => conjugateLabel_apply e t x

omit [FiniteDimensional ℚ K] in
/-- On H the Hermitian pairing is real. -/
theorem pairing_real_of_mem_realSpace {v w : τ → ℂ}
    (hv : v ∈ embeddingRealSpace e) (hw : w ∈ embeddingRealSpace e) :
    (((∑ t, v t * conj (w t)).re : ℝ) : ℂ) = ∑ t, v t * conj (w t) := by
  apply Complex.conj_eq_iff_re.mp
  rw [map_sum]
  let p := Function.Involutive.toPerm _ (conjugateLabel_involutive e)
  refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp p (fun t => v t * conj (w t)))
  intro t _
  change conj (v t * conj (w t)) =
    v (conjugateLabel e t) * conj (w (conjugateLabel e t))
  rw [map_mul, hv t, hw t]

/-- Euclidean dual of the embedded lattice, computed inside H with the real
part of the unnormalized Hermitian pairing. -/
def orderEuclideanDual (A : Subalgebra ℤ K) : Set (τ → ℂ) :=
  {v | v ∈ embeddingRealSpace e ∧
    ∀ x : A, ∃ n : ℤ, (n : ℝ) = (∑ t, e t x.val * conj (v t)).re}

omit [FiniteDimensional ℚ K] in
theorem mem_orderEuclideanDual_iff (A : Subalgebra ℤ K) (v : τ → ℂ) :
    v ∈ orderEuclideanDual e A ↔ v ∈ embeddingRealSpace e ∧
      ∀ x : A, ∃ n : ℤ, (n : ℂ) = ∑ t, e t x.val * conj (v t) := by
  constructor
  · rintro ⟨hv, hi⟩
    refine ⟨hv, fun x => ?_⟩
    obtain ⟨n, hn⟩ := hi x
    refine ⟨n, ?_⟩
    rw [← Complex.ofReal_intCast, hn]
    exact pairing_real_of_mem_realSpace e (embeddings_mem_realSpace e x.val) hv
  · rintro ⟨hv, hi⟩
    refine ⟨hv, fun x => ?_⟩
    obtain ⟨n, hn⟩ := hi x
    exact ⟨n, by rw [← hn, Complex.intCast_re]⟩

/-- Pairing an embedded field element with a conjugate embedded element
recovers the rational trace. -/
theorem pairing_conj_embedding (x y : K) :
    ∑ t, e t x * conj (conj (e t y)) = algebraMap ℚ ℂ (Algebra.trace ℚ K (x * y)) := by
  simp_rw [Complex.conj_conj, ← map_mul]
  rw [e.sum_comp (fun σ => σ (x * y)), trace_eq_sum_embeddings]

theorem conj_embedding_mem_orderEuclideanDual_iff (A : Subalgebra ℤ K) (y : K) :
    (fun t => conj (e t y)) ∈ orderEuclideanDual e A ↔ y ∈ orderTraceDual A := by
  rw [mem_orderEuclideanDual_iff]
  constructor
  · rintro ⟨_, h⟩ x
    obtain ⟨n, hn⟩ := h x
    refine ⟨n, (algebraMap ℚ ℂ).injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply, eq_intCast, hn, pairing_conj_embedding]
  · intro hy
    refine ⟨?_, fun x => ?_⟩
    · intro t
      exact congrArg (conj : ℂ → ℂ) (conjugateLabel_apply e t y)
    · obtain ⟨n, hn⟩ := hy x
      refine ⟨n, ?_⟩
      rw [pairing_conj_embedding, ← hn, ← IsScalarTower.algebraMap_apply, eq_intCast]

/-- Every vector of the Euclidean dual comes from the trace dual. The inverse
embedding matrix reconstructs the underlying field element from its integral
pairings with the chosen basis of the order. -/
theorem orderEuclideanDual_eq_conj_traceDual (A : Subalgebra ℤ K) [IsFractionRing A K]
    (b : Basis ι ℤ A) :
    orderEuclideanDual e A = (fun (y : K) t => conj (e t y)) '' orderTraceDual A := by
  classical
  let _ : Module.Finite ℤ A := Module.Finite.of_basis b
  let c := b.localizationLocalization ℚ ℤ⁰ K
  let U := embeddingMatrix e c
  let V := embeddingMatrix e c.traceDual
  have hUV : U * Vᵀ = 1 := (traceDual_matrix_identities e c).2
  ext v
  constructor
  · intro hv
    have hi := ((mem_orderEuclideanDual_iff e A v).mp hv).2
    choose n hn using (fun i => hi (b i))
    let w : τ → ℂ := fun t => conj (v t)
    let y := ∑ i, n i • c.traceDual i
    have hwU : w ᵥ* U = fun i => (n i : ℂ) := by
      funext i
      refine Eq.trans ?_ (hn i).symm
      apply Finset.sum_congr rfl
      intro t _
      change conj (v t) * e t (c i) = _
      rw [mul_comm, show c i = (b i).val from Basis.localizationLocalization_apply ℚ ℤ⁰ K b i]
    have hw : w = fun t => e t y := by
      calc
        w = (w ᵥ* U) ᵥ* Vᵀ := by rw [Matrix.vecMul_vecMul, hUV, Matrix.vecMul_one]
        _ = fun t => e t y := by
          rw [hwU]
          funext t
          simp [Matrix.vecMul, dotProduct, y, V, embeddingMatrix, zsmul_eq_mul]
    have hy : (fun t => conj (e t y)) = v := by
      funext t
      change conj ((fun t => e t y) t) = _
      rw [← hw]
      exact Complex.conj_conj _
    exact ⟨y, (conj_embedding_mem_orderEuclideanDual_iff e A y).mp (hy.symm ▸ hv), hy⟩
  · rintro ⟨y, hy, rfl⟩
    exact (conj_embedding_mem_orderEuclideanDual_iff e A y).mpr hy

/-- The Euclidean dual for a principal trace dual under the norm criterion. -/
theorem orderEuclideanDual_eq_conj_inv_smul (A : Subalgebra ℤ K) [IsFractionRing A K]
    (b : Basis ι ℤ A) (ρ : K) (hρ : ρ ≠ 0)
    (ht : ∀ x : A, ∃ t : ℤ, algebraMap ℤ ℚ t = Algebra.trace ℚ K (x.val / ρ))
    (hN : Algebra.norm ℚ ρ = (Algebra.discr ℤ b : ℚ) ∨
      Algebra.norm ℚ ρ = -(Algebra.discr ℤ b : ℚ)) :
    orderEuclideanDual e A = (fun (y : K) t => conj (e t y)) '' (ρ⁻¹ • (A : Set K)) := by
  rw [orderEuclideanDual_eq_conj_traceDual e A b, orderTraceDual_eq_inv_smul A b ρ hρ ht hN]

end RSFBase
