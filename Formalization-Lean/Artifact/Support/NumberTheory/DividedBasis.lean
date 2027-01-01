import Artifact.Support.NumberTheory.TraceBasis
import Artifact.Support.NumberTheory.TwoGenerators
import Artifact.Support.NumberTheory.FactorEta

/-! # Integral bases obtained by dividing selected members of an order basis -/

namespace RSFBase
open Module NumberField Polynomial

/-- A factorization with two controlled low coefficients gives a sufficient test
for a diagonal enlargement of an order to be the ring of integers. The discriminant
fixes the index, and the squarefree trace test proves that the list is maximal. -/
theorem dividedBasis_of_factorization {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [NumberField K] (A : Subalgebra ℤ K) [IsFractionRing A K]
    (B : Basis ι ℤ A) (J : Finset ι) {c : ℕ} {d u v : ℤ}
    (hc : 0 < c) (hd : Squarefree d) {F G H : A[X]} (hF : G * H = F)
    (h0 : F.coeff 0 = (c : A) ^ 2 * d * u) (h1 : F.coeff 1 = (c : A) ^ 2 * d * v)
    (hdisc : Algebra.discr ℤ B = ((c : ℤ) ^ 2 * d) ^ J.card)
    (hJ : ∀ i ∈ J, B i ∈ Ideal.span {G.coeff 1 * H.coeff 0, F.coeff 0}) :
    let η := A.val (G.coeff 1 * H.coeff 0) / c
    (∃ E : Basis ι ℤ (𝓞 K), ∀ i, (E i : K) =
      if i ∈ J then (B i).val / (c : K) else (B i).val) ∧
    (∀ x : K, IsIntegral ℤ x ↔ ∃ a b : A, x = a.val + η * b.val) ∧
    η ^ 2 ∈ A := by
  intro η
  let _ : Module.Finite ℤ A := Module.Finite.of_basis B
  obtain ⟨heq, hint, hdiv⟩ := factor_eta A.val hF hc h0 h1
  obtain ⟨E, hE⟩ := integralBasis_of_divided_subalgebra_basis A B J hc hd
    (fun i hi => (hdiv _ (hJ i hi)).2.2.1) hdisc
  refine ⟨⟨E, hE⟩, integral_iff_of_basis_two_generators A E η hint ?_, ?_⟩
  · intro i
    rw [hE]
    split
    · next hi => exact (hdiv _ (hJ i hi)).1
    · exact ⟨B i, 0, by simp⟩
  · change η ^ 2 = _ at heq
    rw [heq]
    have ha (a : A) : A.val a ∈ A := a.property
    exact A.mul_mem (A.intCast_mem d) (ha _)

end RSFBase
