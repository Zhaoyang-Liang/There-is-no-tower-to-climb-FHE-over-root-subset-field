import Artifact.Support.HomomorphicEncryption.Accumulator
import Mathlib.LinearAlgebra.Basis.Basic

/-! # Direct components and trace moments of a weighted sum of input phases -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R B ι κ : Type*} [CommRing R] [CommRing B] [Algebra R B] [Fintype ι] [Fintype κ]
  (φ : R →+* B) (tr : B →ₗ[R] R) (t : Basis κ R B)

/-- Apply the diagonal terms and the weighted trace of the substituted inputs. -/
def traceTransform (d : ι → R) (w : ι → B) (x : ι → R) : R :=
  ∑ i, (d i * x i + tr (w i * φ (x i)))

/-- Add all substituted, weighted inputs before taking any trace. -/
def weightedSubstitution (w : ι → B) (x : ι → R) : B :=
  ∑ i, w i * φ (x i)

/-- Direct terms Z₀ + Tr(Y₀), Z₁ computed using the two components. -/
def traceDirect (d : ι → R) (w : ι → B) (c : ι → R × R) : R × R :=
  ((∑ i, d i * (c i).1) + tr (weightedSubstitution φ w (fun i => (c i).1)),
    ∑ i, d i * (c i).2)

/-- One trace moment for each basis vector of the substitution algebra. -/
def traceMoments (w : ι → B) (c : ι → R × R) (j : κ) : R :=
  tr (t j * weightedSubstitution φ w (fun i => (c i).2))

def traceTargets (s : R) (j : κ) : R := t.repr (φ s) j

/-- The moment expansion is obtained from the actual basis coefficients. -/
theorem traceMoments_target (w : ι → B) (c : ι → R × R) (s : R) :
    target (traceMoments φ tr t w c) (traceTargets φ t s) =
      tr (weightedSubstitution φ w (fun i => (c i).2) * φ s) := by
  let Y := weightedSubstitution φ w (fun i => (c i).2)
  have he : Y * φ s = ∑ j, (t.repr (φ s) j) • (t j * Y) := by
    conv_lhs => rw [mul_comm, ← t.sum_repr (φ s)]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => smul_mul_assoc _ _ _
  change _ = tr (Y * φ s)
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl

/-- Before switching, all diagonal and neighboring contributions give the
weighted transform on the exact pair phases. -/
theorem traceDirect_phase (d : ι → R) (w : ι → B) (c : ι → R × R) (s : R) :
    phase s (traceDirect φ tr d w c) +
      target (traceMoments φ tr t w c) (traceTargets φ t s) =
    traceTransform φ tr d w (fun i => phase s (c i)) := by
  rw [traceMoments_target]
  simp only [traceDirect, traceTransform, weightedSubstitution, phase, map_sum, map_add, map_mul,
    mul_add, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]
  abel

/-- Multiplication, substitution and the relative trace all preserve multiples of L. -/
theorem traceTransform_dvd (L : ℕ) (d : ι → R) (w : ι → B) (x y : ι → R)
    (hxy : ∀ i, (L : R) ∣ x i - y i) :
    (L : R) ∣ traceTransform φ tr d w x - traceTransform φ tr d w y := by
  rw [traceTransform, traceTransform, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  obtain ⟨z, hz⟩ := hxy i
  rw [add_sub_add_comm, ← mul_sub, ← map_sub, ← mul_sub, ← map_sub, hz, map_mul φ, map_natCast φ]
  apply dvd_add
  · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [mul_left_comm, ← show algebraMap R B (L : R) = (L : B) from map_natCast _ _,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact dvd_mul_right _ _

theorem traceDirect_phase_lift (L : ℕ) (d : ι → R) (w : ι → B)
    (c : ι → R × R) (s : R) (y : ι → R) (hy : ∀ i, (L : R) ∣ phase s (c i) - y i) :
    (L : R) ∣ phase s (traceDirect φ tr d w c) +
      target (traceMoments φ tr t w c) (traceTargets φ t s) - traceTransform φ tr d w y := by
  rw [traceDirect_phase]
  exact traceTransform_dvd φ tr L d w _ _ hy

end RSFBase.HomomorphicEncryption
