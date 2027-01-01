import Mathlib.Combinatorics.Nullstellensatz

/-! # Uniqueness of polynomial interpolation on a finite grid -/

namespace RSFBase

open MvPolynomial

/-- Evaluation at all ordered tuples of grid points, including tuples with
repeated coordinates, determines a polynomial with the stated degree bounds. -/
theorem eq_of_eval_grid {k m : ℕ} {F : Type*} [Field F] {v : Fin m → F}
    (hv : Function.Injective v) {P Q : MvPolynomial (Fin k) F}
    (hP : ∀ i, P.degreeOf i < m) (hQ : ∀ i, Q.degreeOf i < m)
    (h : ∀ x : Fin k → Fin m, eval (v ∘ x) P = eval (v ∘ x) Q) : P = Q := by
  classical
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => Finset.univ.image v)
  · intro i
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
    exact (degreeOf_sub_le i P Q).trans_lt (max_lt (hP i) (hQ i))
  · intro y hy
    choose x _ hx using fun i => Finset.mem_image.mp (hy i)
    have he : v ∘ x = y := funext hx
    rw [← he, map_sub, h x, sub_self]

end RSFBase
