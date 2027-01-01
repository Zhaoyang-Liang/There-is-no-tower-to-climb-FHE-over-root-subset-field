import Artifact.Support.NoiseAnalysis.Layers

/-! # Affine recurrences driven by one common source vector

Map A i takes state i to i+1. All source matrices have the same column
index K, even when the state dimensions change. Take entrywise absolute
values only after multiplying the transition matrices along a path.
-/

noncomputable section
namespace RSFBase.NoiseAnalysis
open Matrix

namespace SharedChain

variable {I : ℕ → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {K : Type*} (A : ∀ i, Matrix (I (i+1)) (I i) ℝ)

def bias (m : ∀ i, I i → ℝ) (j : ℕ) : I j → ℝ :=
  ∑ i ∈ Finset.range (j+1), propagator A j i *ᵥ m i

/-- Each column collects every occurrence of the same source. -/
def rows (B : ∀ i, Matrix (I i) K ℝ) (j : ℕ) : Matrix (I j) K ℝ :=
  ∑ i ∈ Finset.range (j+1), propagator A j i * B i

def envelope (q : ∀ i, I i → ℝ) (j : ℕ) : I j → ℝ :=
  ∑ i ∈ Finset.range (j+1), (propagator A j i).map abs *ᵥ q i

variable [Fintype K] (m : ∀ i, I i → ℝ) (B : ∀ i, Matrix (I i) K ℝ)
    (X : K → ℝ) (e ρ : ∀ i, I i → ℝ)

/-- Exact expansion, including the initial state as injection zero. -/
theorem expand (j : ℕ) (h₀ : e 0 = m 0 + B 0 *ᵥ X + ρ 0)
    (h : ∀ i < j, e (i+1) = A i *ᵥ e i + m (i+1) + B (i+1) *ᵥ X + ρ (i+1)) :
    e j = bias A m j + rows A B j *ᵥ X + bias A ρ j := by
  let z : ∀ i, I i → ℝ := fun i => m i + B i *ᵥ X + ρ i
  have hs : e j = ∑ i ∈ Finset.range (j+1), propagator A j i *ᵥ z i := by
    rw [propagate A j e z (fun i hi => by rw [h i hi]; simp only [z, add_assoc]),
      Finset.sum_range_succ', add_comm, h₀]
  rw [hs]
  simp only [z, bias, rows, mulVec_add, mulVec_mulVec, Finset.sum_add_distrib, sum_mulVec]

/-- The residual is controlled separately in every real coordinate. -/
theorem remainder (q : ∀ i, I i → ℝ) (j : ℕ)
    (h₀ : e 0 = m 0 + B 0 *ᵥ X + ρ 0)
    (h : ∀ i < j, e (i+1) = A i *ᵥ e i + m (i+1) + B (i+1) *ᵥ X + ρ (i+1))
    (hq : ∀ i ≤ j, ∀ a, |ρ i a| ≤ q i a) (a : I j) :
    |e j a - bias A m j a - (rows A B j *ᵥ X) a| ≤ envelope A q j a := by
  rw [expand A m B X e ρ j h₀ h, Pi.add_apply, Pi.add_apply]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_left]
  rw [bias, envelope, Finset.sum_apply, Finset.sum_apply, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simpa only [mulVec, dotProduct, Matrix.map_apply, Real.norm_eq_abs] using
    row_le (propagator A j i) (ρ i) a (u := q i) (fun b => by
      rw [Real.norm_eq_abs]; exact hq i hi' b)

end SharedChain

variable {I K : Type*} [Fintype K]

/-- Select the real and imaginary coordinates of one output. -/
def pairValue (p : I × I) (x : I → ℝ) : ℂ := ⟨x p.1, x p.2⟩

def pairRow (p : I × I) (W : Matrix I K ℝ) (k : K) : ℂ := ⟨W p.1 k, W p.2 k⟩

def pairBound (p : I × I) (d : I → ℝ) : ℝ := √(d p.1 ^ 2 + d p.2 ^ 2)

theorem pair_project (p : I × I) (W : Matrix I K ℝ) (X : K → ℝ) :
    project (pairRow p W) X = pairValue p (W *ᵥ X) := by
  apply Complex.ext <;>
    simp [project, pairRow, pairValue, Complex.re_sum, Complex.im_sum, mulVec, dotProduct]

theorem pair_remainder (p : I × I) (x b : I → ℝ) (W : Matrix I K ℝ)
    (X : K → ℝ) (d : I → ℝ) (h : ∀ a, |x a - b a - (W *ᵥ X) a| ≤ d a) :
    ‖pairValue p x - pairValue p b - project (pairRow p W) X‖ ≤ pairBound p d := by
  have hs (a : I) : (x a - b a - (W *ᵥ X) a)^2 ≤ d a ^ 2 :=
    sq_le_sq.mpr ((h a).trans (le_abs_self _))
  rw [pair_project, pairBound, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
  apply Real.sqrt_le_sqrt
  simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pairValue, sq] using
    add_le_add (hs p.1) (hs p.2)

end RSFBase.NoiseAnalysis
