import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.CharP.Defs

/-! # Extending evaluations across an isomorphism modulo an integer -/

namespace RSFBase

/-- A map inducing an isomorphism modulo p lets every evaluation in
characteristic p extend to the larger ring. Different evaluations stay distinct. -/
theorem exists_extend_algHom_of_quotient_equiv {R A F : Type*}
    [CommRing R] [CommRing A] [CommRing F] (p : ℕ) [CharP F p]
    (i : R →ₐ[ℤ] A)
    (e : (R ⧸ Ideal.span {(p : R)}) ≃ₐ[ℤ] (A ⧸ Ideal.span {(p : A)}))
    (he : ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (i x)) :
    ∃ L : (R →ₐ[ℤ] F) → (A →ₐ[ℤ] F), (∀ φ x, L φ (i x) = φ x) ∧ Function.Injective L := by
  let I : Ideal R := Ideal.span {(p : R)}
  let J : Ideal A := Ideal.span {(p : A)}
  have hk (φ : R →ₐ[ℤ] F) : I ≤ RingHom.ker φ := by
    rw [show I = Ideal.span {(p : R)} from rfl, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker, map_natCast, CharP.cast_eq_zero F p]
  let lift (φ : R →ₐ[ℤ] F) := Ideal.Quotient.liftₐ I φ
    (fun _ h => RingHom.mem_ker.mp (hk φ h))
  let L (φ : R →ₐ[ℤ] F) := ((lift φ).comp e.symm.toAlgHom).comp (Ideal.Quotient.mkₐ ℤ J)
  have hL (φ : R →ₐ[ℤ] F) (x : R) : L φ (i x) = φ x := by
    change lift φ (e.symm (Ideal.Quotient.mk _ (i x))) = φ x
    rw [← he, e.symm_apply_apply]
    rfl
  refine ⟨L, hL, fun φ ψ h => ?_⟩
  ext x
  rw [← hL, ← hL ψ, h]

end RSFBase
