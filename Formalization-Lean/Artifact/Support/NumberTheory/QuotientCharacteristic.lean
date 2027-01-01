import Artifact.Support.NumberTheory.GenericCharacteristic
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Quotient
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Reducing an integral basis and multiplication matrices -/

noncomputable section
namespace RSFBase
open Module Matrix

section Basis

variable {I A : Type*} [CommRing A]

/-- The canonical algebra structure on A/pA. The modulus need not be prime. -/
abbrev quotientModAlgebra (p : ℕ) (A : Type*) [CommRing A] :
    Algebra (ZMod p) (A ⧸ Ideal.span {(p : A)}) := by
  have hp : (p : A ⧸ Ideal.span {(p : A)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : A)})) p,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  exact ZMod.algebra' _ _ (ringChar.dvd hp)

variable (p : ℕ) [Algebra (ZMod p) (A ⧸ Ideal.span {(p : A)})]

/-- The additive quotient by the multiples of p agrees with the ring
quotient by the principal ideal (p). -/
def modNEquivQuotient :
    ModN A p ≃ₗ[ZMod p] (A ⧸ Ideal.span {(p : A)}) := by
  have h : LinearMap.range (LinearMap.lsmul ℤ A p) =
      (Ideal.span {(p : A)}).restrictScalars ℤ := by
    ext x
    change x ∈ LinearMap.range (LinearMap.lsmul ℤ A p) ↔ x ∈ Ideal.span {(p : A)}
    rw [LinearMap.mem_range, Ideal.mem_span_singleton]
    simp only [LinearMap.lsmul_apply, zsmul_eq_mul, Int.cast_natCast, dvd_def, eq_comm]
  let e : ModN A p ≃+ (A ⧸ Ideal.span {(p : A)}) :=
    (Submodule.quotEquivOfEq _ _ h).toAddEquiv
  exact { e with map_smul' := ZMod.map_smul e }

theorem modNEquivQuotient_mk (x : A) :
    modNEquivQuotient p (ModN.mkQ p x) = Ideal.Quotient.mk (Ideal.span {(p : A)}) x := rfl

variable [NeZero p] (b : Basis I ℤ A)

/-- Reduction of an integral basis to a basis modulo p. -/
def quotientBasis : Basis I (ZMod p) (A ⧸ Ideal.span {(p : A)}) :=
  (ModN.basis (n := p) b).map (modNEquivQuotient p)

@[simp]
theorem quotientBasis_apply (i : I) :
    quotientBasis p b i = Ideal.Quotient.mk (Ideal.span {(p : A)}) (b i) := by
  rw [quotientBasis, Basis.map_apply, ModN.basis_apply_eq_mkQ, modNEquivQuotient_mk]

variable [Fintype I]

theorem quotientBasis_repr (x : A) (i : I) :
    (quotientBasis p b).repr (Ideal.Quotient.mk (Ideal.span {(p : A)}) x) i =
      (b.repr x i : ZMod p) := by
  let q := Ideal.Quotient.mk (Ideal.span {(p : A)})
  let v : I → ZMod p := fun j => (b.repr x j : ZMod p)
  have h : (quotientBasis p b).equivFun.symm v = q x := by
    rw [Basis.equivFun_symm_apply]
    have he := congrArg q (b.sum_repr x)
    rw [map_sum] at he
    simpa only [v, quotientBasis_apply, Int.cast_smul_eq_zsmul, map_zsmul] using he
  rw [← Basis.equivFun_apply, ← h, LinearEquiv.apply_symm_apply]

variable [DecidableEq I]

/-- Left multiplication commutes with reduction in the induced basis. -/
theorem leftMulMatrix_quotientBasis (x : A) :
    Algebra.leftMulMatrix (quotientBasis p b) (Ideal.Quotient.mk (Ideal.span {(p : A)}) x) =
      (Algebra.leftMulMatrix b x).map (algebraMap ℤ (ZMod p)) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, quotientBasis_apply, ← map_mul, quotientBasis_repr,
    Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, eq_intCast]

/-- Extending to any ZMod p-algebra gives the same matrix as extending
the original integral coefficients directly. -/
theorem leftMulMatrix_quotientBasis_map (x : A) (L : Type*) [CommRing L] [Algebra (ZMod p) L] :
    (Algebra.leftMulMatrix (quotientBasis p b)
      (Ideal.Quotient.mk (Ideal.span {(p : A)}) x)).map (algebraMap (ZMod p) L) =
      (Algebra.leftMulMatrix b x).map (algebraMap ℤ L) := by
  rw [leftMulMatrix_quotientBasis]
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, eq_intCast, map_intCast, eq_intCast]

end Basis

open scoped NumberField

variable {I ι K Ω τ L : Type*} [Fintype I] [DecidableEq I] [Fintype ι] [Fintype τ]
    [Field K] [CharZero K] [Field Ω] [CharZero Ω] [CommRing L]

/-- The factorization after reduction, computed with multiplication on the
quotient A/pA itself. Both algebra structures may be chosen by the caller. -/
theorem generic_charpoly_order_quotient (p : ℕ) [NeZero p]
    (A : Subalgebra ℤ K) [IsFractionRing A K] [Algebra (ZMod p) (A ⧸ Ideal.span {(p : A)})]
    [Algebra (ZMod p) L] (b : Basis I ℤ A) (σ : τ → K →ₐ[ℚ] Ω) (hσ : Function.Injective σ)
    (hc : Fintype.card I = Fintype.card τ) (x : ι → A) (π : 𝓞 Ω →+* L) :
    Matrix.charpoly (∑ j, (MvPolynomial.X j : MvPolynomial ι L) •
      (Algebra.leftMulMatrix (quotientBasis p b)
        (Ideal.Quotient.mk (Ideal.span {(p : A)}) (x j))).map
          (algebraMap (ZMod p) (MvPolynomial ι L))) =
    ∏ t, (Polynomial.X - Polynomial.C
      (∑ j, MvPolynomial.X j * MvPolynomial.C (π (orderEmbeddingIntoIntegers A b (σ t) (x j))))) := by
  simp_rw [leftMulMatrix_quotientBasis_map]
  exact generic_charpoly_order_reduction A b σ hσ hc x π

/-- For prime p and any target ring of characteristic p, use the canonical
ZMod p-algebra structures on the quotient and the target. -/
theorem generic_charpoly_order_quotient_of_charP (p : ℕ) [Fact p.Prime] [CharP L p]
    (A : Subalgebra ℤ K) [IsFractionRing A K] (b : Basis I ℤ A)
    (σ : τ → K →ₐ[ℚ] Ω) (hσ : Function.Injective σ) (hc : Fintype.card I = Fintype.card τ)
    (x : ι → A) (π : 𝓞 Ω →+* L) :
    let _ := quotientModAlgebra p A
    let _ := ZMod.algebra L p
    Matrix.charpoly (∑ j, (MvPolynomial.X j : MvPolynomial ι L) •
      (Algebra.leftMulMatrix (quotientBasis p b)
        (Ideal.Quotient.mk (Ideal.span {(p : A)}) (x j))).map
          (algebraMap (ZMod p) (MvPolynomial ι L))) =
    ∏ t, (Polynomial.X - Polynomial.C
      (∑ j, MvPolynomial.X j * MvPolynomial.C (π (orderEmbeddingIntoIntegers A b (σ t) (x j))))) := by
  intro qalg lalg
  exact generic_charpoly_order_quotient p A b σ hσ hc x π

end RSFBase
