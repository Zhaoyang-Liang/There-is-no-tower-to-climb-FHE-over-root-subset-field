import Artifact.Support.NumberTheory.QuotientCharacteristic

/-! # Residue homomorphisms of an order and multiplication on its quotient -/

noncomputable section
namespace RSFBase
open Module Matrix
open scoped NumberField

variable {I ι K Ω τ L : Type*} [Fintype I] [DecidableEq I] [Fintype ι] [Fintype τ]
    [Field K] [CharZero K] [Field Ω] [CharZero Ω] [CommRing L]

variable (p : ℕ) [CharP L p] (A : Subalgebra ℤ K) (b : Basis I ℤ A)
    (σ : τ → K →ₐ[ℚ] Ω)

/-- Compose each integral embedding with reduction and factor through A/pA.
No distinctness after reduction is required. -/
def reducedOrderHom (π : 𝓞 Ω →+* L) (t : τ) : (A ⧸ Ideal.span {(p : A)}) →+* L := by
  let f := π.comp (orderEmbeddingIntoIntegers A b (σ t)).toRingHom
  have h : Ideal.span {(p : A)} ≤ RingHom.ker f := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero L p]
  exact Ideal.Quotient.lift _ f (fun _ hx => RingHom.mem_ker.mp (h hx))

omit [DecidableEq I] [Fintype τ] in
@[simp]
theorem reducedOrderHom_mk (π : 𝓞 Ω →+* L) (t : τ) (x : A) :
    reducedOrderHom p A b σ π t (Ideal.Quotient.mk (Ideal.span {(p : A)}) x) =
      π (orderEmbeddingIntoIntegers A b (σ t) x) := by
  rw [reducedOrderHom, Ideal.Quotient.lift_mk]
  rfl

variable [NeZero p] [IsFractionRing A K] [Algebra (ZMod p) (A ⧸ Ideal.span {(p : A)})]
    [Algebra (ZMod p) L]
    (hσ : Function.Injective σ) (hc : Fintype.card I = Fintype.card τ) (π : 𝓞 Ω →+* L)

include hσ hc in
/-- Generic multiplication by an arbitrary family of elements of A/pA has
one linear factor for each embedding label, counted with repetitions. -/
theorem generic_charpoly_reducedOrderHom (x : ι → A ⧸ Ideal.span {(p : A)}) :
    Matrix.charpoly (∑ j, (MvPolynomial.X j : MvPolynomial ι L) •
      (Algebra.leftMulMatrix (quotientBasis p b) (x j)).map
        (algebraMap (ZMod p) (MvPolynomial ι L))) =
    ∏ t, (Polynomial.X - Polynomial.C
      (∑ j, MvPolynomial.X j * MvPolynomial.C (reducedOrderHom p A b σ π t (x j)))) := by
  choose y hy using fun j => Ideal.Quotient.mk_surjective (x j)
  simp_rw [← hy, reducedOrderHom_mk]
  exact generic_charpoly_order_quotient p A b σ hσ hc y π

include hσ hc in
/-- Evaluating the single generic variable at one gives the characteristic
polynomial of multiplication by any element of A/pA. -/
theorem charpoly_reducedOrderHom (x : A ⧸ Ideal.span {(p : A)}) :
    Matrix.charpoly ((Algebra.leftMulMatrix (quotientBasis p b) x).map
      (algebraMap (ZMod p) L)) =
    ∏ t, (Polynomial.X - Polynomial.C (reducedOrderHom p A b σ π t x)) := by
  let φ := MvPolynomial.eval (fun _ : Unit => (1 : L))
  have h := generic_charpoly_reducedOrderHom p A b σ hσ hc π (fun _ : Unit => x)
  have hm : (∑ j, (MvPolynomial.X j : MvPolynomial Unit L) •
      (Algebra.leftMulMatrix (quotientBasis p b) x).map
        (algebraMap (ZMod p) (MvPolynomial Unit L))).map φ =
      (Algebra.leftMulMatrix (quotientBasis p b) x).map (algebraMap (ZMod p) L) := by
    ext i k : 1
    simp only [Fintype.sum_unique, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      φ, map_mul, MvPolynomial.eval_X, MvPolynomial.algebraMap_apply, MvPolynomial.eval_C, one_mul]
  rw [← hm, Matrix.charpoly_map, h]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X]
  simp only [Fintype.sum_unique, φ, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, one_mul]

end RSFBase
