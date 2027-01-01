import Artifact.Article.Orders.Resultant
import Artifact.Article.Orders.ConductorShift
import Artifact.Support.Polynomial.ResultantIdeal

/-! # The translated constant coefficients and the original resultant -/

namespace RSF
open Polynomial RSFBase RootSubsetFields

variable {m : ℕ}

/-- For any integral lift of the selected factor and any shift satisfying the
congruence, the two displayed ideals of the coefficient order are equal. -/
theorem trinomialResultant_span (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) {c : ℕ} {d r : ℤ}
    (hD : (intTrinomial m).discr = (c : ℤ) ^ 2 * d)
    (hr : ((m : ℤ) - 1) * r ≡ 2 * m [ZMOD trinomialDiscFactor m])
    {g q : (coefficientRing (root (trinomial m)) T)[X]}
    (hg : g.map (algebraMap (coefficientRing (root (trinomial m)) T)
      (trinomial m).SplittingField) = subsetPoly (root (trinomial m)) T)
    (hgq : g * q = (intTrinomial m).map (algebraMap ℤ (coefficientRing (root (trinomial m)) T))) :
    let A := coefficientRing (root (trinomial m)) T
    let G := g.comp (X + C (r : A))
    let H := q.comp (X + C (r : A))
    Ideal.span {(c : A), trinomialResultant m T} = Ideal.span {(c : A), G.coeff 0, H.coeff 0} := by
  classical
  intro A G H
  obtain ⟨g', q', hg', _, hgm, hqm, _, _, _, he, hρ⟩ :=
    subsetResultant_spec _ T (intTrinomial_all_roots hm)
  have hi : Function.Injective (algebraMap A (trinomial m).SplittingField) :=
    fun _ _ e => Subtype.ext (Subtype.ext e)
  have hge : g' = g := Polynomial.map_injective _ hi (hg'.trans hg.symm)
  subst g'
  have hqe : q' = q := mul_left_cancel₀ hgm.ne_zero (he.trans hgq.symm)
  rw [hqe] at hρ hqm
  have hF := (trinomial_translate_factorization hgq hm hev hr hD).1
  rw [show trinomialResultant m T = g.resultant q from hρ]
  exact span_pair_resultant_eq_span_triple_translate (c : A) (r : A) g q hgm hqm
    (trinomial_translate_X_mem hm hev hr hD hF)

end RSF
