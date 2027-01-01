import Artifact.Article.Orders.ConductorIdeal
import Artifact.Article.Orders.ResultantIdeal
import Artifact.Support.NumberTheory.OrderInterval

/-! # Conductor, integrality and the interval of orders -/

namespace RSF
open RSFBase RootSubsetFields Polynomial

/-- The ideal with the two generators c and ρ is independent of the shift. -/
theorem conductor_and_integrality {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card) (hkm : T.card < m)
    {c : ℕ} {d : ℤ} (hc : 0 < c) (hd : Squarefree d)
    (hD : (intTrinomial m).discr = (c : ℤ) ^ 2 * d) :
    let A := coefficientRing (root (trinomial m)) T
    let K := rootField (trinomial m) T
    orderConductor A = Ideal.span {(c : A), trinomialResultant m T} ∧
      ∀ x : K, IsIntegral ℤ x ↔ (c : K) * x ∈ A ∧ (trinomialResultant m T).val * x ∈ A := by
  classical
  intro A K
  obtain ⟨r, hr⟩ := exists_trinomial_shift hm hev
  obtain ⟨g, q, hg, _, _, _, _, _, _, hgq⟩ :=
    exists_subsetPoly_factors _ T (intTrinomial_all_roots hm)
  obtain ⟨b, _⟩ := modifiedBasis hm hev T r g hg
  let _ : Module.Finite ℤ A := Module.Finite.of_basis b
  have hC : orderConductor A = Ideal.span {(c : A), trinomialResultant m T} :=
    (orderConductor_eq_span_three hm hev T hk hkm hc hd hD hr hg hgq).trans
      (trinomialResultant_span hm hev T hD hr hg hgq).symm
  refine ⟨hC, fun x => ?_⟩
  have hc' : (c : A) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hv : (c : A).val = (c : K) := map_natCast A.val c
  exact (isIntegral_iff_of_orderConductor_eq_pair A hc' hC x).trans (by rw [hv])

/-- The order correspondence is explicitly I ↦ A + ηI. All shifts satisfying
the congruence give this correspondence, with their respective generators η. -/
theorem intermediateOrders {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card)
    {c : ℕ} {d r : ℤ} (hc : 0 < c) (hd : Squarefree d)
    (hD : (intTrinomial m).discr = (c : ℤ) ^ 2 * d)
    (hr : ((m : ℤ) - 1) * r ≡ 2 * m [ZMOD trinomialDiscFactor m])
    {g q : (coefficientRing (root (trinomial m)) T)[X]}
    (hg : g.map (algebraMap (coefficientRing (root (trinomial m)) T)
      (trinomial m).SplittingField) = subsetPoly (root (trinomial m)) T)
    (hgq : g * q = (intTrinomial m).map (algebraMap ℤ (coefficientRing (root (trinomial m)) T))) :
    let A := coefficientRing (root (trinomial m)) T
    let K := rootField (trinomial m) T
    let G := g.comp (X + C (r : A))
    let H := q.comp (X + C (r : A))
    let η := A.val (G.coeff 1 * H.coeff 0) / c
    ∃ e : {I : Ideal A // orderConductor A ≤ I} ≃o
          {R : Subalgebra ℤ K // A ≤ R ∧ R ≤ integralClosure ℤ K},
      (∀ I x, x ∈ (e I).val ↔ ∃ a b : A, b ∈ I.val ∧ x = a.val + η * b.val) ∧
      ∀ R x, x ∈ (e.symm R).val ↔ x.val * η ∈ R.val := by
  intro A K G H η
  obtain ⟨_, _, _, _, hrng, hη⟩ := explicitIntegralBasis hm hev T hk hc hd hD hr hg hgq
  exact ⟨intermediateOrderEquiv A η hη hrng, mem_intermediateOrderEquiv A η hη hrng,
    mem_intermediateOrderEquiv_symm A η hη hrng⟩

end RSF
