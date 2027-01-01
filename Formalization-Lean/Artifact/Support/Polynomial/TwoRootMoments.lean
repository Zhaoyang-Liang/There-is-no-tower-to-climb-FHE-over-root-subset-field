import Artifact.Support.Polynomial.DirectTracePolynomial
import Artifact.Support.Polynomial.TwoRootTrace

/-! # Trace moments in the two-generator algebra -/

noncomputable section
namespace RSFBase.TwoRoot
open Polynomial DirectTrace
open scoped TensorProduct

variable {R S γ : Type*} [CommRing R] [CommRing S] [Fintype γ]
  {g h : R[X]} {k : ℕ}

/-- The coefficients in the tensor power basis recover a weight by evaluating
the corresponding polynomial in the two marked generators. -/
theorem gridValue_basis (hg : g.Monic) (hh : h.Monic) (w : Quotient g h) :
    gridValue (fun i l => algebraMap R (Quotient g h) ((basis hg hh).repr w (i, l)))
      (generator g h false) (generator g h true) = w := by
  have hs := (basis hg hh).sum_repr w
  rw [Fintype.sum_prod_type] at hs
  refine Eq.trans ?_ hs
  unfold gridValue
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [basis_apply, Algebra.smul_def, mul_assoc]
  simp [generator, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]

/-- The algebraic quantity computed by direct trace. -/
def mixedTrace (φ : R →+* Quotient g h) (W : γ → Quotient g h) (x : γ → R) (a b : ℕ) : R :=
  Algebra.trace R (Quotient g h)
    ((generator g h false) ^ a * (generator g h true) ^ b * ∑ s, W s * φ (x s))

/-- The actual direct computation uses only polynomial representatives of
the input and the integral coordinates of each weight. -/
def momentPolynomial (hg : g.Monic) (hh : h.Monic)
    (P : R → MvPolynomial (Fin k) ℤ) (W : γ → Quotient g h) (x : γ → R)
    (f : ℤ[X]) (m : ℕ) (η : ℕ → ℤ) (a b : ℕ) : MvPolynomial (Fin k) ℤ :=
  polynomial (fun s i l => P ((basis hg hh).repr (W s) (i, l))) (P ∘ x) f m η a b

/-- Evaluation of a weight uses its original tuple, before substitution. -/
theorem gridValue_basis_eval (hg : g.Monic) (hh : h.Monic)
    (P : R → MvPolynomial (Fin k) ℤ) (w : Quotient g h) (v : Fin k → S)
    (σ : Quotient g h →+* S) (hP : ∀ c, MvPolynomial.aeval v (P c) =
      σ (algebraMap R (Quotient g h) c)) :
    gridValue (fun i l => MvPolynomial.aeval v (P ((basis hg hh).repr w (i, l))))
      (σ (generator g h false)) (σ (generator g h true)) = σ w := by
  simp_rw [hP]
  rw [← map_gridValue, gridValue_basis]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m b : ℕ} {f : ℤ[X]} {η : ℕ → ℤ}

/-- Direct evaluation agrees with the relative trace for every coordinate
system splitting the two generators over the selected and outside roots. -/
theorem eval_momentPolynomial (hg : g.Monic) (hh : h.Monic)
    (P : R → MvPolynomial (Fin k) ℤ) (φ : R →+* Quotient g h)
    (W : γ → Quotient g h) (x : γ → R) (a : ℕ)
    (hf : f.Monic) (hd : f.natDegree = m) (hm : 0 < m)
    (β : ι → S) (hβ : ∀ i, aeval (β i) f = 0)
    (hη : ∀ q : Fin m, (η (q.val + b) : S) = ∑ i, β i ^ (q.val + b))
    (U : Finset ι) (t : Fin k ≃ ↑U) (σ : R →+* S)
    (w : (↑U × ↑(Uᶜ : Finset ι)) → (Quotient g h →+* S))
    (hw : ∀ p r, w p (algebraMap R (Quotient g h) r) = σ r)
    (h₀ : ∀ p, w p (generator g h false) = β p.1)
    (h₁ : ∀ p, w p (generator g h true) = β p.2)
    (htr : ∀ z, σ (Algebra.trace R (Quotient g h) z) = ∑ p, w p z)
    (hP : ∀ c, MvPolynomial.aeval (fun i => β (t i)) (P c) = σ c)
    (hP' : ∀ c r (l : (Uᶜ : Finset ι)),
      MvPolynomial.aeval (Function.update (fun i => β (t i)) r (β l)) (P c) =
        w (t r, l) (φ c)) :
    MvPolynomial.aeval (fun i => β (t i)) (momentPolynomial hg hh P W x f m η a b) =
      (Matrix.vandermonde (fun i => β (t i))).det * σ (mixedTrace φ W x a b) := by
  rw [momentPolynomial, mixedTrace, htr]
  simp only [map_mul, map_pow, h₀, h₁, map_sum]
  refine eval_polynomial_ordered _ _ hf hd hm hβ hη a U t
    (fun p => ∑ s, w p (W s) * w p (φ (x s))) ?_
  intro r l
  refine Finset.sum_congr rfl fun s _ => ?_
  have hv := gridValue_basis_eval hg hh P (W s) (fun i => β (t i)) (w (t r, l))
    (fun c => (hP c).trans (hw _ c).symm)
  rw [h₀, h₁] at hv
  exact congrArg₂ (· * ·) hv (hP' (x s) r l)

end RSFBase.TwoRoot
