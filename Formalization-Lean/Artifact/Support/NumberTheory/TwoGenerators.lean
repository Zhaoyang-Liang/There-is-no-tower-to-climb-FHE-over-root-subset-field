import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # Recognizing the ring of integers via two generators over an order -/

namespace RSFBase
open Module NumberField

/-- It suffices to express the members of one integral basis using 1 and η. -/
theorem integral_iff_of_basis_two_generators {K I : Type*} [Field K] [NumberField K]
    (A : Subalgebra ℤ K) [Module.Finite ℤ A] (E : Basis I ℤ (𝓞 K))
    (η : K) (hη : IsIntegral ℤ η)
    (hE : ∀ i, ∃ a b : A, (E i : K) = a.val + η * b.val) (x : K) :
    IsIntegral ℤ x ↔ ∃ a b : A, x = a.val + η * b.val := by
  constructor
  · intro hx
    let y : 𝓞 K := ⟨x, hx⟩
    have hy : y ∈ Submodule.span ℤ (Set.range E) := by rw [E.span_eq]; trivial
    change ∃ a b : A, (y : K) = a.val + η * b.val
    clear_value y
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact hE i
    | zero => exact ⟨0, 0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨a, b, hu⟩ := hu
      obtain ⟨c, d, hv⟩ := hv
      refine ⟨a + c, b + d, ?_⟩
      change (u : K) + (v : K) = a.val + c.val + η * (b.val + d.val)
      rw [hu, hv]
      ring
    | smul r u _ hu =>
      obtain ⟨a, b, hu⟩ := hu
      refine ⟨r • a, r • b, ?_⟩
      change r • (u : K) = r • a.val + η * (r • b.val)
      rw [hu]
      simp only [zsmul_eq_mul]
      ring
  · rintro ⟨a, b, rfl⟩
    have hi (t : A) : IsIntegral ℤ (t.val : K) :=
      (Algebra.IsIntegral.isIntegral t).map A.val
    exact (hi a).add (hη.mul (hi b))

end RSFBase
