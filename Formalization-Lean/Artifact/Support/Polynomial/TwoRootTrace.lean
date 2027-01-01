import Artifact.Support.Polynomial.TwoRootQuotient
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Evaluating traces on a full set of distinct characters -/

namespace RSFBase
open Matrix Polynomial

variable {R A L ι κ : Type*} [CommRing R] [CommRing A] [Field L]
  [Algebra R A] [Algebra R L] [Fintype ι] [Fintype κ]

/-- For a finite free algebra, as many distinct scalar evaluations as the
rank diagonalize the multiplication matrices. No field hypothesis on the
coefficient ring and no algebraic closedness of the target are required. -/
theorem map_trace_eq_sum_of_injective (b : Module.Basis κ R A)
    (w : ι → (A →ₐ[R] L)) (hw : Function.Injective w)
    (hc : Fintype.card κ = Fintype.card ι) (z : A) :
    algebraMap R L (Algebra.trace R A z) = ∑ i, w i z := by
  classical
  let c := b.reindex (Fintype.equivOfCardEq hc)
  let M := Matrix.of fun i j => w i (c j)
  let P := (Algebra.leftMulMatrix c z).map (algebraMap R L)
  have hM : IsUnit M.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
    let f := (c.constr (M' := L) L).symm
    exact ((linearIndependent_algHom_toLinearMap R A L).comp w hw).map'
      f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)
  have he : M * P = Matrix.diagonal (fun i => w i z) * M := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    have hs := congrArg (w i) (c.sum_repr (z * c j))
    simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes] at hs
    simp only [M, P, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
    rw [← hs]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [Algebra.trace_eq_matrix_trace c, AddMonoidHom.map_trace]
  change P.trace = _
  calc
    _ = (M * P * M⁻¹).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul M hM, Matrix.one_mul]
    _ = _ := by
      rw [he, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.mul_one,
        Matrix.trace_diagonal]

namespace TwoRoot

variable {g h : R[X]}

/-- For two monic quotients splitting into distinct linear factors, the
relative trace is the sum of evaluations on the rectangular grid. -/
theorem map_trace_eq_sum_eval (hg : g.Monic) (hh : h.Monic)
    {x : ι → L} {y : κ → L} (hxi : Function.Injective x) (hyi : Function.Injective y)
    (hx : ∀ i, aeval (x i) g = 0) (hy : ∀ j, aeval (y j) h = 0)
    (dx : g.natDegree = Fintype.card ι) (dy : h.natDegree = Fintype.card κ)
    (z : Quotient g h) :
    algebraMap R L (Algebra.trace R (Quotient g h) z) =
      ∑ p : ι × κ, eval (hx p.1) (hy p.2) z := by
  refine map_trace_eq_sum_of_injective (basis hg hh)
    (fun p : ι × κ => eval (hx p.1) (hy p.2)) ?_ ?_ z
  · intro p q he
    apply Prod.ext
    · apply hxi
      have he' := DFunLike.congr_fun he (generator g h false)
      simpa only [generator, eval_left] using he'
    · apply hyi
      have he' := DFunLike.congr_fun he (generator g h true)
      simpa only [generator, eval_right] using he'
  · simp [dx, dy]

omit [Algebra R L] in
/-- Ring-homomorphism version, allowing a different coefficient map at
each embedding of the base ring. -/
theorem exists_trace_evaluations (hg : g.Monic) (hh : h.Monic)
    (σ : R →+* L) {x : ι → L} {y : κ → L} (hxi : Function.Injective x)
    (hyi : Function.Injective y) (hx : ∀ i, Polynomial.eval (x i) (g.map σ) = 0)
    (hy : ∀ j, Polynomial.eval (y j) (h.map σ) = 0)
    (dx : g.natDegree = Fintype.card ι) (dy : h.natDegree = Fintype.card κ) :
    ∃ w : ι × κ → (Quotient g h →+* L),
      (∀ p r, w p (algebraMap R (Quotient g h) r) = σ r) ∧
      (∀ p, w p (generator g h false) = x p.1) ∧ (∀ p, w p (generator g h true) = y p.2) ∧
      (∀ z, σ (Algebra.trace R (Quotient g h) z) = ∑ p, w p z) := by
  let _ := σ.toAlgebra
  have hx' (i) : aeval (x i) g = 0 := by rw [← eval_map_algebraMap]; exact hx i
  have hy' (j) : aeval (y j) h = 0 := by rw [← eval_map_algebraMap]; exact hy j
  let W (p : ι × κ) := eval (hx' p.1) (hy' p.2)
  exact ⟨fun p => (W p).toRingHom, fun p => (W p).commutes, fun _ => eval_left _ _,
    fun _ => eval_right _ _, map_trace_eq_sum_eval hg hh hxi hyi hx' hy' dx dy⟩

end TwoRoot
end RSFBase
