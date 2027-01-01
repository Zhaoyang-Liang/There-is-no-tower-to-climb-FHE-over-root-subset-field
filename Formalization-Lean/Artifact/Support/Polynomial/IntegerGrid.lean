import Artifact.Support.Polynomial.GridEvaluation

/-! # Integral polynomials determined by a full grid in characteristic zero -/

namespace RSFBase
open MvPolynomial

theorem eq_of_aeval_grid {k m : ℕ} {F : Type*} [Field F] [CharZero F] {v : Fin m → F}
    (hv : Function.Injective v) {P Q : MvPolynomial (Fin k) ℤ}
    (hP : ∀ i, P.degreeOf i < m) (hQ : ∀ i, Q.degreeOf i < m)
    (h : ∀ x : Fin k → Fin m, aeval (v ∘ x) P = aeval (v ∘ x) Q) : P = Q := by
  have inj : Function.Injective (algebraMap ℤ F) := Int.cast_injective
  have hm (p : MvPolynomial (Fin k) ℤ) (hp : ∀ i, p.degreeOf i < m) (i : Fin k) :
      (map (algebraMap ℤ F) p).degreeOf i < m := by
    have h0 := lt_of_le_of_lt (Nat.zero_le _) (hp i)
    rw [degreeOf_lt_iff h0]
    intro d hd
    exact (degreeOf_lt_iff h0).mp (hp i) d (support_map_subset _ _ hd)
  apply MvPolynomial.map_injective _ inj
  refine eq_of_eval_grid hv (hm P hP) (hm Q hQ) fun x => ?_
  rw [eval_map, eval_map]
  exact h x

end RSFBase
