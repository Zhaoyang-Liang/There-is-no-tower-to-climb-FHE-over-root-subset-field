import Artifact.Support.Polynomial.RemainderQuotient
import Artifact.Support.NumberTheory.OrderConductor
import Artifact.Support.NumberTheory.FactorEtaMultiples
import Artifact.Article.Orders.CoefficientQuotient

/-! # The conductor ideal from the translated constant terms -/

namespace RSF

open RSFBase RootSubsetFields NumberField Polynomial

/-- The first formula for the conductor, including the case c = 1. -/
theorem orderConductor_eq_span_three {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card) (hkm : T.card < m)
    {c : ℕ} {d r : ℤ} (hc : 0 < c) (hd : Squarefree d)
    (hD : (intTrinomial m).discr = (c : ℤ) ^ 2 * d)
    (hr : ((m : ℤ) - 1) * r ≡ 2 * m [ZMOD trinomialDiscFactor m])
    {g q : (coefficientRing (root (trinomial m)) T)[X]}
    (hg : g.map (algebraMap (coefficientRing (root (trinomial m)) T)
      (trinomial m).SplittingField) = subsetPoly (root (trinomial m)) T)
    (hgq : g * q = (intTrinomial m).map (algebraMap ℤ (coefficientRing (root (trinomial m)) T))) :
    let A := coefficientRing (root (trinomial m)) T
    let G := g.comp (X + C (r : A))
    let H := q.comp (X + C (r : A))
    orderConductor A = Ideal.span {(c : A), G.coeff 0, H.coeff 0} := by
  intro A G H
  let K := rootField (trinomial m) T
  let _ : NumberField K := NumberField.mk
  let F := ((intTrinomial m).comp (X + C r)).map (algebraMap ℤ A)
  let η := A.val (G.coeff 1 * H.coeff 0) / c
  obtain ⟨B, _, hB, _, hgen, _⟩ := explicitIntegralBasis hm hev T hk hc hd hD hr hg hgq
  obtain ⟨hF, u, v, h0, h1⟩ := trinomial_translate_factorization hgq hm hev hr hD
  have hi : Function.Injective (algebraMap A (trinomial m).SplittingField) :=
    fun _ _ e => Subtype.ext (Subtype.ext e)
  have hgm : g.Monic := monic_of_injective hi (hg.symm ▸ subsetPoly_monic _ _)
  have hG : G.Monic := hgm.comp_X_add_C _
  refine remainderMinor_span_eq_of_le hm hk hc F G H hF hG B hB ?_ ?_
  · intro x hx
    apply (mem_orderConductor_iff_mul_eta A η hgen).mpr
    obtain ⟨a, ha⟩ := factor_eta_mul_mem_range A.val hF hc h0 h1 hx
    change A.val x * η ∈ A
    rw [← ha]
    exact a.property
  · obtain ⟨i, hi', _, hcard, _⟩ := coefficientOrderQuotient hm hev T hk hkm hc hd hD
    exact ((card_quotient_orderConductor A η hgen i hi').trans hcard).ge

end RSF
