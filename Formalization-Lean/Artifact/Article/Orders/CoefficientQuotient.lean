import Artifact.Article.Orders.ExplicitBasis

/-! # The quotient by the coefficient order, index, maximality and field discriminant -/

namespace RSF
open RSFBase RootSubsetFields NumberField

/-- All four conclusions about the inclusion of the coefficient ring, using
the actual divided basis. No choices of shift, factorization or basis are required. -/
theorem coefficientOrderQuotient {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card) (hkm : T.card < m)
    {c : ℕ} {d : ℤ} (hc : 0 < c) (hd : Squarefree d)
    (hD : (intTrinomial m).discr = (c : ℤ) ^ 2 * d) :
    let K := rootField (trinomial m) T
    let _ : NumberField K := NumberField.mk
    let A := coefficientRing (root (trinomial m)) T
    let n := (m - 2).choose (T.card - 1)
    ∃ i : A →ₐ[ℤ] 𝓞 K, (∀ x : A, (i x : K) = x.val) ∧
      Nonempty (((𝓞 K) ⧸ i.toLinearMap.range) ≃+ (Fin n → ZMod c)) ∧
      Nat.card ((𝓞 K) ⧸ i.toLinearMap.range) = c ^ n ∧
      (A = integralClosure ℤ K ↔ Squarefree (trinomialDiscFactor m)) ∧
      NumberField.discr K = d ^ n := by
  classical
  intro K inst A n
  obtain ⟨i, hi, _⟩ := coefficientRing_index_discr hm hev T hk
  obtain ⟨r, hr⟩ := exists_trinomial_shift hm hev
  obtain ⟨g, q, hg, _, _, _, _, _, _, hgq⟩ :=
    exists_subsetPoly_factors _ T (intTrinomial_all_roots hm)
  obtain ⟨b, B, _, hb, _⟩ := explicitIntegralBasis hm hev T hk hc hd hD hr hg hgq
  refine ⟨i, hi, quotient_of_divided_basis hm hev T hk hkm hc hd hD i hi b B ?_⟩
  intro J
  apply Subtype.ext
  refine (hi (b J)).trans ?_
  change (b J).val = (if J ∈ dividedIndices hm T.card then (c : ℤ) else 1) • (B J : K)
  rw [hb]
  split
  · rw [zsmul_eq_mul, Int.cast_natCast]
    exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc.ne')).symm
  · rw [one_smul]

end RSF
