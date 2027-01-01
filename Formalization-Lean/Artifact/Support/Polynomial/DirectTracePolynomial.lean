import Artifact.Support.Polynomial.DirectTraceSum
import Artifact.Support.LinearAlgebra.SchurPolynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Integer polynomials for direct trace moments -/

noncomputable section
namespace RSFBase.DirectTrace
open Polynomial Matrix

variable {k m d e : ℕ} {γ : Type*} [Fintype γ]
  {S : Type*} [CommRing S]

/-- A finite coefficient rectangle in the two marked variables. -/
def gridValue (w : Fin d → Fin e → S) (u v : S) : S :=
  ∑ i, ∑ l, w i l * u ^ i.val * v ^ l.val

theorem map_gridValue {A : Type*} [CommRing A] (σ : A →+* S)
    (w : Fin d → Fin e → A) (u v : A) :
    σ (gridValue w u v) = gridValue (fun i l => σ (w i l)) (σ u) (σ v) := by
  simp only [gridValue, map_sum, map_mul, map_pow]

/-- Substitution in the single slot r, keeping the other variables formal. -/
def replace (r : Fin k) (p : MvPolynomial (Fin k) ℤ) : (MvPolynomial (Fin k) ℤ)[X] :=
  MvPolynomial.aeval (Function.update (fun i => C (MvPolynomial.X i)) r X) p

theorem eval_replace (x : Fin k → S) (y : S) (r : Fin k) (p : MvPolynomial (Fin k) ℤ) :
    eval₂RingHom (MvPolynomial.aeval x).toRingHom y (replace r p) =
      MvPolynomial.aeval (Function.update x r y) p := by
  let φ := eval₂RingHom (MvPolynomial.aeval (R := ℤ) x).toRingHom y
  let ψ : MvPolynomial (Fin k) ℤ →ₐ[ℤ] (MvPolynomial (Fin k) ℤ)[X] :=
    MvPolynomial.aeval (Function.update (fun i => C (MvPolynomial.X i)) r X)
  suffices he : φ.toIntAlgHom.comp ψ = MvPolynomial.aeval (Function.update x r y) from
    DFunLike.congr_fun he p
  apply MvPolynomial.algHom_ext
  intro i
  change φ (ψ (MvPolynomial.X i)) = _
  by_cases hi : i = r
  · subst i
    simp [φ, ψ]
  · simp [φ, ψ, Function.update_of_ne hi]

variable (W : γ → Fin d → Fin e → MvPolynomial (Fin k) ℤ)
  (c : γ → MvPolynomial (Fin k) ℤ)

/-- The raw polynomial in the replacement variable. The Vandermonde factor
makes its value zero at repeated tuples before any coefficient extraction. -/
def rowPolynomial (r : Fin k) : (MvPolynomial (Fin k) ℤ)[X] :=
  C (vandermonde (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℤ)).det *
    ∑ l, gridValue (fun i j => C (W l i j)) (C (MvPolynomial.X r)) X * replace r (c l)

/-- Coordinates in the replacement variable after division by the monic f. -/
def rowCoefficients (f : ℤ[X]) (m : ℕ) (r : Fin k) (q : Fin m) : MvPolynomial (Fin k) ℤ :=
  ((rowPolynomial W c r) %ₘ f.map (algebraMap ℤ (MvPolynomial (Fin k) ℤ))).coeff q.val

/-- Direct computation over the integers, without evaluating any roots. -/
def polynomial (f : ℤ[X]) (m : ℕ) (η : ℕ → ℤ) (a b : ℕ) : MvPolynomial (Fin k) ℤ :=
  directTraceSum (fun n => MvPolynomial.C (η n)) MvPolynomial.X (rowCoefficients W c f m) a b

theorem eval_rowPolynomial (x : Fin k → S) (y : S) (r : Fin k) :
    eval₂RingHom (MvPolynomial.aeval x).toRingHom y (rowPolynomial W c r) =
      (vandermonde x).det *
        ∑ l, gridValue (fun i j => MvPolynomial.aeval x (W l i j)) (x r) y *
          MvPolynomial.aeval (Function.update x r y) (c l) := by
  rw [rowPolynomial, map_mul, map_sum]
  simp_rw [map_mul, map_gridValue, eval_replace]
  simp [det_vandermonde]

theorem eval_rowCoefficients {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = m) (hm : 0 < m)
    (x : Fin k → S) (y : S) (hy : aeval y f = 0) (r : Fin k) :
    momentEval (fun q => MvPolynomial.aeval x (rowCoefficients W c f m r q)) y =
      (vandermonde x).det *
        ∑ l, gridValue (fun i j => MvPolynomial.aeval x (W l i j)) (x r) y *
          MvPolynomial.aeval (Function.update x r y) (c l) := by
  let σ := (MvPolynomial.aeval (R := ℤ) x).toRingHom
  let F := f.map (algebraMap ℤ (MvPolynomial (Fin k) ℤ))
  have hF : F.natDegree = m := (hf.natDegree_map _).trans hd
  have hne : F ≠ 1 := fun h => by rw [h, natDegree_one] at hF; omega
  have hdeg : (rowPolynomial W c r %ₘ F).natDegree < m :=
    (natDegree_modByMonic_lt _ (hf.map _) hne).trans_eq hF
  have hy' : F.eval₂ σ y = 0 := by
    rw [show F = _ from rfl, eval₂_map,
      show σ.comp (algebraMap ℤ (MvPolynomial (Fin k) ℤ)) = algebraMap ℤ S from
        Subsingleton.elim _ _]
    exact hy
  rw [← eval_rowPolynomial W c x y r, coe_eval₂RingHom,
    ← eval₂_modByMonic_eq_self_of_root hy', eval₂_eq_sum_range' σ hdeg y, Finset.sum_range]
  rfl

theorem eval_polynomial (f : ℤ[X]) (m : ℕ) (η : ℕ → ℤ) (a b : ℕ) (x : Fin k → S) :
    MvPolynomial.aeval x (polynomial W c f m η a b) =
      directTraceSum (fun n => (η n : S)) x
        (fun r q => MvPolynomial.aeval x (rowCoefficients W c f m r q)) a b := by
  rw [polynomial, ← AlgHom.coe_toRingHom, map_directTraceSum]
  simp only [Function.comp_def, AlgHom.coe_toRingHom, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, algebraMap_int_eq, Int.coe_castRingHom]

variable {ι : Type*} [Fintype ι] {β : ι → S} {η : ℕ → ℤ} {f : ℤ[X]} {b : ℕ}
    (hf : f.Monic) (hd : f.natDegree = m) (hm : 0 < m)
    (hβ : ∀ i, aeval (β i) f = 0)
    (hη : ∀ q : Fin m, (η (q.val + b) : S) = ∑ i, β i ^ (q.val + b))

include hf hd hm hβ hη

/-- The output at repeated labels is zero, even though no neighboring subset
is defined there. This supplies the missing tuples for interpolation. -/
theorem eval_polynomial_repeated (a : ℕ) (t : Fin k → ι) (ht : ¬ Function.Injective t) :
    MvPolynomial.aeval (β ∘ t) (polynomial W c f m η a b) = 0 := by
  rw [eval_polynomial]
  refine directTraceSum_eq_zero_of_vanishing t _ a hη ?_
  intro r i
  have hz : (vandermonde (β ∘ t)).det = 0 := by
    obtain ⟨r, s, he, hne⟩ := Function.not_injective_iff.mp ht
    rw [Matrix.det_vandermonde]
    rcases lt_or_gt_of_ne hne with h | h
    · refine Finset.prod_eq_zero (Finset.mem_univ r) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) ?_)
      simp [he]
    · refine Finset.prod_eq_zero (Finset.mem_univ s) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) ?_)
      simp [he]
  rw [eval_rowCoefficients W c hf hd hm _ _ (hβ i), hz, zero_mul]

/-- On a distinct tuple, the direct polynomial is the Vandermonde determinant
times the mixed moment of the specified array. Only the outside evaluations
of the substituted input have to agree with that array. -/
theorem eval_polynomial_ordered [DecidableEq ι] (a : ℕ) (U : Finset ι) (t : Fin k ≃ ↑U)
    (v : (↑U × ↑(Uᶜ : Finset ι)) → S)
    (hv : ∀ (r : Fin k) (l : (Uᶜ : Finset ι)),
       (∑ s, gridValue (fun i j => MvPolynomial.aeval (fun z => β (t z)) (W s i j))
           (β (t r)) (β l) *
         MvPolynomial.aeval (Function.update (fun z => β (t z)) r (β l)) (c s)) =
         v (t r, l)) :
    MvPolynomial.aeval (fun z => β (t z)) (polynomial W c f m η a b) =
      (vandermonde (fun z => β (t z))).det *
        ∑ p, β p.1 ^ a * β p.2 ^ b * v p := by
  rw [eval_polynomial]
  refine directTraceSum_eq_complement U t _ a _ v hη ?_
  intro r l
  rw [eval_rowCoefficients W c hf hd hm _ _ (hβ l), hv]

end RSFBase.DirectTrace
