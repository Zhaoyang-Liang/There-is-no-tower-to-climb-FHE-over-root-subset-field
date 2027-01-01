import Artifact.Support.NoiseAnalysis.Moments
import Artifact.Support.NoiseAnalysis.Deterministic

/-! # Finite chains with changing state dimensions

The input is injection 0. Injection j+1 enters after map j. Identity
rows can retain saved values. No covariance blocks are discarded.
-/

noncomputable section
namespace RSFBase.NoiseAnalysis
open Matrix MeasureTheory

variable {I : ℕ → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

section
variable {R : Type*} [Semiring R]
    (A : ∀ j, Matrix (I (j+1)) (I j) R)

/-- Product of the subsequent maps from state j to state l. -/
def propagator : (l j : ℕ) → Matrix (I l) (I j) R
  | 0, j => if h : j = 0 then h.symm ▸ (1 : Matrix (I 0) (I 0) R) else 0
  | l+1, j => if h : j = l+1 then h.symm ▸ (1 : Matrix (I (l+1)) (I (l+1)) R)
    else A l * propagator l j

theorem propagator_self (l : ℕ) : propagator A l l = 1 := by
  cases l <;> simp [propagator]

theorem propagate (l : ℕ) (x z : ∀ j, I j → R)
    (h : ∀ j < l, x (j+1) = A j *ᵥ x j + z (j+1)) :
    x l = propagator A l 0 *ᵥ x 0 +
      ∑ j ∈ Finset.range l, propagator A l (j+1) *ᵥ z (j+1) := by
  induction l with
  | zero => simp [propagator_self]
  | succ l ih =>
    have hs (j : ℕ) (hj : j ≤ l) :
        propagator A (l+1) j = A l * propagator A l j := by
      rw [propagator, dite_eq_right (by omega)]
    rw [h l (by omega), ih (fun j hj => h j (by omega)), mulVec_add, mulVec_sum, mulVec_mulVec,
      Finset.sum_range_succ, propagator_self, one_mulVec, ← add_assoc, hs 0 (by omega)]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    rw [mulVec_mulVec, hs (j+1) (Finset.mem_range.mp hj)]

end

variable (A : ∀ j, Matrix (I (j+1)) (I j) ℂ)

abbrev Indices (I : ℕ → Type*) (l : ℕ) := (j : Fin (l+1)) × I j.val

def stacked (l : ℕ) (z : ∀ j, I j → ℂ) (a : Indices I l) := z a.1.val a.2

def propagationMatrix (l : ℕ) : Matrix (I l) (Indices I l) ℂ :=
  Matrix.of fun i a => propagator A l a.1.val i a.2

theorem propagate_stacked (l : ℕ) (x z : ∀ j, I j → ℂ) (hx : x 0 = z 0)
    (h : ∀ j < l, x (j+1) = A j *ᵥ x j + z (j+1)) :
    x l = propagationMatrix A l *ᵥ stacked l z := by
  rw [propagate A l x z h, hx, Finset.sum_range]
  funext i
  rw [Pi.add_apply, Finset.sum_apply]
  conv_rhs => rw [mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_succ]
  rfl

theorem propagation_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (l : ℕ) (x z : Ω → ∀ j, I j → ℂ) (hx : ∀ ω, x ω 0 = z ω 0)
    (h : ∀ ω, ∀ j < l, x ω (j+1) = A j *ᵥ x ω j + z ω (j+1))
    (hZ : ∀ j ≤ l, ∀ i, MemLp (fun ω => z ω j i) 2 μ) :
    let P := propagationMatrix A l
    covarianceMatrix μ (fun ω => x ω l) =
      P * covarianceMatrix μ (fun ω => stacked l (z ω)) * Pᴴ := by
  intro P
  have he : (fun ω => x ω l) = fun ω => P *ᵥ stacked l (z ω) :=
    funext fun ω => propagate_stacked A l (x ω) (z ω) (hx ω) (h ω)
  rw [he]
  exact covariance_map P fun i => hZ i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2

end RSFBase.NoiseAnalysis
