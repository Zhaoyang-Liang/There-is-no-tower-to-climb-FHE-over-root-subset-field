import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Ideal.Span

/-! # A criterion for the factor ideal of a translated polynomial -/

namespace RSFBase
open Polynomial
variable {R : Type*} [CommRing R] {G H : R[X]}

/-- Both a product and its derivative belong to the ideal of the factors.
A linear combination equal to a unit times X thus places X in the ideal. -/
theorem X_mem_span_pair_of_derivative {A B F : R[X]} {u : R} (hF : G * H = F)
    (hu : IsUnit u) (he : A * F.derivative - B * F = C u * X) :
    X ∈ Ideal.span {G, H} := by
  let I := Ideal.span {G, H}
  have hG : G ∈ I := Ideal.subset_span (by simp)
  have hH : H ∈ I := Ideal.subset_span (by simp)
  have hf : F ∈ I := by rw [← hF]; exact I.mul_mem_left G hH
  have hf' : F.derivative ∈ I := by
    rw [← hF, derivative_mul]
    exact I.add_mem (I.mul_mem_left _ hH) (I.mul_mem_right _ hG)
  apply (I.unit_mul_mem_iff_mem (hu.map C)).mp
  rw [← he]
  exact I.sub_mem (I.mul_mem_left _ hf') (I.mul_mem_left _ hf)

/-- Modulo X each polynomial can be replaced by its constant coefficient. -/
theorem span_pair_eq_span_X_coeff_zero (hX : X ∈ Ideal.span {G, H}) :
    Ideal.span {G, H} = Ideal.span {X, C (G.coeff 0), C (H.coeff 0)} := by
  have hiff {I : Ideal R[X]} (hx : X ∈ I) (p : R[X]) :
      p ∈ I ↔ C (p.coeff 0) ∈ I := by
    have h := I.mul_mem_left p.divX hx
    constructor
    · intro hp
      have h' := I.sub_mem hp h
      rwa [show p - p.divX * X = C (p.coeff 0) from
        sub_eq_iff_eq_add'.mpr (divX_mul_X_add p).symm] at h'
    · intro hp
      simpa only [divX_mul_X_add] using I.add_mem h hp
  have hx : X ∈ Ideal.span {X, C (G.coeff 0), C (H.coeff 0)} :=
    Ideal.subset_span (by simp)
  apply le_antisymm <;> rw [Ideal.span_le]
  · exact Set.insert_subset_iff.mpr ⟨(hiff hx G).mpr (Ideal.subset_span (by simp)),
      Set.singleton_subset_iff.mpr ((hiff hx H).mpr (Ideal.subset_span (by simp)))⟩
  · exact Set.insert_subset_iff.mpr ⟨hX, Set.insert_subset_iff.mpr
      ⟨(hiff hX G).mp (Ideal.subset_span (by simp)),
        Set.singleton_subset_iff.mpr ((hiff hX H).mp (Ideal.subset_span (by simp)))⟩⟩

end RSFBase
