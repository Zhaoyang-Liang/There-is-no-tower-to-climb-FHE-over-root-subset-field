import Artifact.Support.Polynomial.TwoRoot
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The tensor presentation of R[u,v]/(g(u), h(v)) -/

noncomputable section

namespace RSFBase.TwoRoot

open Polynomial
open scoped TensorProduct

variable {R : Type*} [CommRing R] (g h : R[X])

/-- The two variables are indexed by false and true, in that order. -/
def relationIdeal : Ideal (MvPolynomial Bool R) :=
  Ideal.span {aeval (MvPolynomial.X false) g, aeval (MvPolynomial.X true) h}

abbrev BivariateQuotient := MvPolynomial Bool R ⧸ relationIdeal g h

/-- Residue classes of the two variables. -/
def variableClass (b : Bool) : BivariateQuotient g h :=
  Ideal.Quotient.mkₐ R (relationIdeal g h) (MvPolynomial.X b)

/-- The corresponding two generators in the tensor product. -/
def generator : Bool → Quotient g h
  | false => AdjoinRoot.root g ⊗ₜ[R] 1
  | true => 1 ⊗ₜ[R] AdjoinRoot.root h

private def toTensor : BivariateQuotient g h →ₐ[R] Quotient g h := by
  let φ : MvPolynomial Bool R →ₐ[R] Quotient g h := MvPolynomial.aeval (generator g h)
  refine Ideal.Quotient.liftₐ (relationIdeal g h) φ ?_
  change relationIdeal g h ≤ RingHom.ker φ
  rw [relationIdeal, Ideal.span_le, Set.pair_subset_iff]
  constructor
  · change φ (aeval (MvPolynomial.X false) g) = 0
    rw [← aeval_algHom_apply, show φ (MvPolynomial.X false) =
        generator g h false from MvPolynomial.aeval_X _ _]
    exact AdjoinRoot.aeval_algHom_eq_zero g
      (Algebra.TensorProduct.includeLeft : AdjoinRoot g →ₐ[R] Quotient g h)
  · change φ (aeval (MvPolynomial.X true) h) = 0
    rw [← aeval_algHom_apply, show φ (MvPolynomial.X true) =
        generator g h true from MvPolynomial.aeval_X _ _]
    exact AdjoinRoot.aeval_algHom_eq_zero h
      (Algebra.TensorProduct.includeRight : AdjoinRoot h →ₐ[R] Quotient g h)

private theorem toTensor_variable (b : Bool) :
    toTensor g h (variableClass g h b) = generator g h b :=
  MvPolynomial.aeval_X _ _

private theorem relation_left : aeval (variableClass g h false) g = 0 := by
  rw [variableClass, aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

private theorem relation_right : aeval (variableClass g h true) h = 0 := by
  rw [variableClass, aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private def fromTensor : Quotient g h →ₐ[R] BivariateQuotient g h :=
  Algebra.TensorProduct.lift
    (AdjoinRoot.liftAlgHom g (Algebra.ofId R _) (variableClass g h false) (relation_left g h))
    (AdjoinRoot.liftAlgHom h (Algebra.ofId R _) (variableClass g h true) (relation_right g h))
    (fun _ _ => Commute.all _ _)

private theorem fromTensor_generator (b : Bool) :
    fromTensor g h (generator g h b) = variableClass g h b := by
  cases b
  · simpa [generator, fromTensor] using AdjoinRoot.liftAlgHom_root g
      (Algebra.ofId R _) (variableClass g h false) (relation_left g h)
  · simpa [generator, fromTensor] using AdjoinRoot.liftAlgHom_root h
      (Algebra.ofId R _) (variableClass g h true) (relation_right g h)

/-- No monicity, nonzero or domain hypotheses are needed to identify these two presentations. -/
def bivariateEquiv : BivariateQuotient g h ≃ₐ[R] Quotient g h := by
  refine AlgEquiv.ofAlgHom (toTensor g h) (fromTensor g h) ?_ ?_
  · apply Algebra.TensorProduct.ext
    · apply AdjoinRoot.algHom_ext
      change toTensor g h (fromTensor g h (generator g h false)) = generator g h false
      rw [fromTensor_generator, toTensor_variable]
    · apply AdjoinRoot.algHom_ext
      change toTensor g h (fromTensor g h (generator g h true)) = generator g h true
      rw [fromTensor_generator, toTensor_variable]
  · apply Ideal.Quotient.algHom_ext R
    apply MvPolynomial.algHom_ext
    intro b
    change fromTensor g h (toTensor g h (variableClass g h b)) = variableClass g h b
    rw [toTensor_variable, fromTensor_generator]

theorem bivariateEquiv_variable (b : Bool) :
    bivariateEquiv g h (variableClass g h b) = generator g h b :=
  toTensor_variable g h b

variable {g h} {E : Type*} [Field E] [Algebra R E] {x y : E}
    (hx : aeval x g = 0) (hy : aeval y h = 0)

/-- Transporting evaluation across the equivalence is ordinary bivariate evaluation. -/
theorem eval_bivariate (p : MvPolynomial Bool R) :
    eval hx hy (bivariateEquiv g h (Ideal.Quotient.mkₐ R (relationIdeal g h) p)) =
      MvPolynomial.aeval (fun b : Bool => if b then y else x) p := by
  suffices he : ((eval hx hy).comp (bivariateEquiv g h).toAlgHom).comp
      (Ideal.Quotient.mkₐ R (relationIdeal g h)) =
        MvPolynomial.aeval (fun b : Bool => if b then y else x) from DFunLike.congr_fun he p
  apply MvPolynomial.algHom_ext
  intro b
  change eval hx hy (bivariateEquiv g h (variableClass g h b)) = _
  rw [bivariateEquiv_variable, MvPolynomial.aeval_X]
  cases b
  · exact eval_left hx hy
  · exact eval_right hx hy

/-- The only bivariate polynomial relations are the two prescribed equations
whenever evaluation on the tensor presentation is injective. -/
theorem ker_aeval_eq_relationIdeal (hi : Function.Injective (eval hx hy)) :
    RingHom.ker (MvPolynomial.aeval (R := R) (fun b : Bool => if b then y else x)) =
      relationIdeal g h := by
  ext p
  rw [RingHom.mem_ker, ← eval_bivariate hx hy, ← map_zero (eval hx hy), hi.eq_iff,
    ← map_zero (bivariateEquiv g h), (bivariateEquiv g h).injective.eq_iff,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

/-- A basis of the bivariate quotient, indexed by the two exponent ranges. -/
def bivariateBasis (hg : g.Monic) (hh : h.Monic) :
    Module.Basis (Fin g.natDegree × Fin h.natDegree) R (BivariateQuotient g h) :=
  (basis hg hh).map (bivariateEquiv g h).symm.toLinearEquiv

theorem bivariateBasis_apply (hg : g.Monic) (hh : h.Monic)
    (i : Fin g.natDegree) (j : Fin h.natDegree) :
    bivariateBasis hg hh (i, j) =
      variableClass g h false ^ i.val * variableClass g h true ^ j.val := by
  apply (bivariateEquiv g h).injective
  rw [bivariateBasis, Module.Basis.map_apply]
  change bivariateEquiv g h ((bivariateEquiv g h).symm (basis hg hh (i, j))) = _
  rw [AlgEquiv.apply_symm_apply, basis_apply, map_mul, map_pow, map_pow,
    bivariateEquiv_variable, bivariateEquiv_variable]
  simp [generator, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]

end RSFBase.TwoRoot
