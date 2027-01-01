import Artifact.Support.LinearAlgebra.RealInterpolation
import Artifact.Support.Analysis.ProportionalGains
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Bounds for interpolation with conjugate pairs -/

noncomputable section
namespace RSFBase
open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- A conjugation-invariant real sum can be evaluated on any set containing
exactly one member of each conjugate pair. -/
theorem sum_eq_twice_reps (c : Equiv.Perm ι) (D : Set ι) [Fintype D]
    (hD : ∀ i, i ∈ D ↔ c i ∉ D) (f : ι → ℝ) (hf : ∀ i, f (c i) = f i) :
    ∑ i, f i = 2 * ∑ i : D, f i := by
  classical
  let e : D ≃ {i // i ∉ D} := c.subtypeEquiv hD
  rw [two_mul, ← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ D) f]
  congr 1
  · rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ D)) (inferInstance : Fintype D)]
  · exact (Fintype.sum_equiv e (fun i => f i) (fun i => f i) fun i => (hf i).symm).symm

/-- If conjugation permutes rows of an invertible evaluation matrix, it
permutes columns of its inverse by exactly the same permutation. -/
theorem conj_inv_of_conj_rows [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : IsUnit M.det)
    (c : Equiv.Perm ι) (hc : ∀ i j, conj (M i j) = M (c i) j) (i j : ι) :
    conj (M⁻¹ i j) = M⁻¹ i (c j) := by
  let N := Matrix.of fun a b => conj (M⁻¹ a (c b))
  have hN : N * M = 1 := by
    ext a b : 1
    calc
      _ = ∑ t, conj (M⁻¹ a (c t) * M (c t) b) := by
        simp only [N, Matrix.mul_apply, of_apply, map_mul, ← hc, starRingEnd_self_apply]
      _ = conj ((M⁻¹ * M) a b) := by
        rw [Matrix.mul_apply, map_sum]
        exact Equiv.sum_comp c (fun t => conj (M⁻¹ a t * M t b))
      _ = _ := by rw [nonsing_inv_mul _ hM]; simp [one_apply]
  have he : M⁻¹ i j = conj (M⁻¹ i (c j)) := congrArg (fun X => X i j) (inv_eq_left_inv hN)
  rw [he, starRingEnd_self_apply]

/-- No row of an invertible complex matrix has zero Euclidean norm. -/
theorem sqrt_sum_sq_row_pos [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : IsUnit M.det) (i : ι) : 0 < Real.sqrt (∑ j, ‖M i j‖ ^ 2) := by
  have hn : ∃ j, M i j ≠ 0 := by
    by_contra! h
    have he : (M * M⁻¹) i i = 1 := by rw [mul_nonsing_inv _ hM, one_apply_eq]
    simp [Matrix.mul_apply, h] at he
  obtain ⟨j, hj⟩ := hn
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j, Finset.mem_univ j, pow_pos (norm_pos_iff.mpr hj) 2⟩)

/-- Euclidean row estimate for an arbitrary complex input. -/
theorem norm_mulVec_le_row_sqrt {κ : Type*} (M : Matrix κ ι ℂ) (y : ι → ℂ) (i : κ) :
    ‖(M *ᵥ y) i‖ ≤ Real.sqrt (∑ j, ‖M i j‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2) := by
  rw [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The cubic arithmetic-geometric mean inequality in a form that retains
the factor three for summation. -/
theorem triple_mul_le_sum_cubes {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * (x * y * z) ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
  have h := mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
    (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))
  linarith only [h]

/-- Cauchy-Schwarz after diagonal scaling. Only the representatives need
bounds when the input and diagonal have conjugacy-invariant magnitudes. -/
theorem norm_mulVec_diagonal_reps_le [DecidableEq ι] {κ : Type*} [Fintype κ] [Nonempty κ]
    (M : Matrix κ ι ℂ) (c : Equiv.Perm ι) (D : Set ι) [Fintype D]
    (hD : ∀ i, i ∈ D ↔ c i ∉ D) (d y : ι → ℂ)
    (hd : ∀ i, ‖d (c i)‖ = ‖d i‖) (hy : ∀ i, ‖y (c i)‖ = ‖y i‖)
    (p : D → ℝ) (hp : ∀ i : D, ‖y i‖ ≤ p i) :
    ‖(M * diagonal d) *ᵥ y‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => Real.sqrt (∑ j, ‖M i j‖ ^ 2)) *
      Real.sqrt (2 * ∑ i : D, ‖d i‖ ^ 2 * p i ^ 2) := by
  rw [← mulVec_mulVec]
  refine (pi_norm_le_iff_of_nonempty _).mpr fun j =>
    (norm_mulVec_le_row_sqrt _ _ _).trans ?_
  apply mul_le_mul _ _ (Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans (Finset.le_sup'
      (fun i => Real.sqrt (∑ a, ‖M i a‖ ^ 2)) (Finset.mem_univ j)))
  · exact Finset.le_sup' (fun i => Real.sqrt (∑ a, ‖M i a‖ ^ 2)) (Finset.mem_univ j)
  · apply Real.sqrt_le_sqrt
    simp_rw [mulVec_diagonal, norm_mul, mul_pow]
    rw [sum_eq_twice_reps c D hD (fun i => ‖d i‖ ^ 2 * ‖y i‖ ^ 2)
      (by intro i; rw [hd, hy])]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hp i) _) (sq_nonneg _))
      (by norm_num)

/-- Cubic coefficients paired across conjugate inputs give one nonnegative
linear constraint per degree. -/
def tripleCoeffWeights {κ : Type*} (D : Set ι) (C : ι → ℂ) (L : ι → κ → ℂ) :
    Matrix D κ ℝ :=
  Matrix.of fun i j => 2 * ‖C i‖ * ‖L i j‖ ^ 3

/-- A triple product of coefficients is bounded by the average of the three
cubic constraints. The maximum column load controls all outputs at once. -/
theorem norm_mulVec_triple_le_gainLoad {κ α : Type*} [Fintype κ] [Nonempty κ]
    [Fintype α] [Nonempty α] (M : Matrix α ι ℂ) (c : Equiv.Perm ι)
    (D : Set ι) [Fintype D] (hD : ∀ i, i ∈ D ↔ c i ∉ D)
    (hM : ∀ j i, ‖M j (c i)‖ = ‖M j i‖)
    (C : ι → ℂ) (L : ι → κ → ℂ) (a : α → Fin 3 → κ)
    (he : ∀ j (i : D), M j i = C i * ∏ t : Fin 3, L i (a j t))
    (y : ι → ℂ) (hy : ∀ i, ‖y (c i)‖ = ‖y i‖)
    (p : D → ℝ) (hp : ∀ i : D, ‖y i‖ ≤ p i) :
    ‖M *ᵥ y‖ ≤ gainLoad (tripleCoeffWeights D C L) p := by
  let A := tripleCoeffWeights D C L
  refine (pi_norm_le_iff_of_nonempty _).mpr fun j => ?_
  rw [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  rw [sum_eq_twice_reps c D hD (fun i => ‖M j i‖ * ‖y i‖)
    (by intro i; rw [hM, hy])]
  have H : 3 * (2 * ∑ i : D, ‖M j i‖ * ‖y i‖) ≤
      (∑ i : D, A i (a j 0) * p i) + (∑ i : D, A i (a j 1) * p i) +
        (∑ i : D, A i (a j 2) * p i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_left
      (triple_mul_le_sum_cubes (norm_nonneg (L i (a j 0))) (norm_nonneg (L i (a j 1)))
        (norm_nonneg (L i (a j 2))))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg (C i)))
        ((norm_nonneg _).trans (hp i)))
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp i) (norm_nonneg (M j i)))
        (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 3)) ?_
    rw [he, Fin.prod_univ_three]
    simp only [norm_mul, A, tripleCoeffWeights, of_apply]
    linarith only [h]
  change _ ≤ gainLoad A p
  linarith only [H, gainLoad_column_le A p (a j 0), gainLoad_column_le A p (a j 1),
    gainLoad_column_le A p (a j 2)]

end RSFBase
