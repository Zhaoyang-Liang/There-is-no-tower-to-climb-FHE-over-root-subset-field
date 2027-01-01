import Artifact.Article.Orders.ModTwoGenerators
import Artifact.Support.NumberTheory.LocalGeneration

/-! # Generation of intermediate orders from reductions modulo primes -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields NumberField

variable {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card)
    (A : Subalgebra ℤ (rootField (trinomial m) T))
    (hA : coefficientRing (root (trinomial m)) T ≤ A)
    (hO : A ≤ integralClosure ℤ (rootField (trinomial m) T))

include hm hev hk hA hO in
/-- At every prime outside the finite set of prime divisors of the index of
the first elementary symmetric function, this element generates the reduction. -/
theorem firstESymm_generates_away_from_index :
    ∃ x : A, x.val = subsetESymmIn ℚ (root (trinomial m)) T 1 ∧
      let n := Nat.card (A ⧸ (Algebra.adjoin ℤ ({x} : Set A)).toSubmodule)
      0 < n ∧ ∀ p : ℕ, p.Prime → p ∉ n.primeFactors →
        Algebra.adjoin ℤ ({Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : A)}) x} :
          Set (A ⧸ Ideal.span {(p : A)})) = ⊤ := by
  obtain ⟨x, hx, _, hfin⟩ := finiteIndexFirstESymm hm hev T hk A hA hO
  refine ⟨x, hx, ?_⟩
  intro n
  have hn : 0 < n := Nat.card_pos
  refine ⟨hn, fun p hp hpn => adjoin_mod_of_coprime_index x (hp.coprime_iff_not_dvd.mpr ?_)⟩
  exact fun h => hpn (Nat.mem_primeFactors.mpr ⟨hp, h, hn.ne'⟩)

include hm hev hk hA hO in
/-- Any common local bound of at least two generators lifts to a global bound. -/
theorem intermediateOrder_generators_of_quotients {r : ℕ} (hr : 2 ≤ r)
    (hloc : ∀ p : ℕ, p.Prime → ∃ v : Fin r → A ⧸ Ideal.span {(p : A)},
      Algebra.adjoin ℤ (Set.range v) = ⊤) :
    ∃ v : Fin r → A, Algebra.adjoin ℤ (Set.range v) = ⊤ := by
  let K := rootField (trinomial m) T
  let _ : NumberField K := NumberField.mk
  let j : A →ₐ[ℤ] 𝓞 K := Subalgebra.inclusion hO
  let _ : Module.Finite ℤ A :=
    Module.Finite.of_injective j.toLinearMap (Subalgebra.inclusion_injective hO)
  obtain ⟨x, _, hx, _⟩ := finiteIndexFirstESymm hm hev T hk A hA hO
  exact exists_generators_of_quotients A hr x hx hloc

include hm hev hA hO in
/-- For k generators the prime two is automatic, leaving only odd primes. -/
theorem intermediateOrder_generators_of_odd_quotients (hk₂ : 2 ≤ T.card) (hkm : T.card < m)
    (hloc : ∀ p : ℕ, p.Prime → Odd p → ∃ v : Fin T.card → A ⧸ Ideal.span {(p : A)},
      Algebra.adjoin ℤ (Set.range v) = ⊤) :
    ∃ v : Fin T.card → A, Algebra.adjoin ℤ (Set.range v) = ⊤ := by
  have hk' : 1 ≤ T.card := by omega
  refine intermediateOrder_generators_of_quotients hm hev T hk' A hA hO hk₂ ?_
  intro p hp
  rcases hp.eq_two_or_odd with rfl | hodd
  · simpa only [Nat.cast_ofNat] using!
      (show ∃ v : Fin T.card → A ⧸ Ideal.span {(2 : A)}, Algebra.adjoin ℤ (Set.range v) = ⊤
        from ⟨_, adjoin_esymm_mod_two hm hev T hk' hkm A hA hO⟩)
  · exact hloc p hp (Nat.odd_iff.mpr hodd)

/-- For (m,k) = (74,3), a two-generator bound at all primes suffices. -/
theorem intermediateOrder_two_generators_74_of_quotients
    (S : Finset (Roots (trinomial 74))) (hS : S.card = 3)
    (B : Subalgebra ℤ (rootField (trinomial 74) S))
    (hB : coefficientRing (root (trinomial 74)) S ≤ B)
    (hI : B ≤ integralClosure ℤ (rootField (trinomial 74) S))
    (hloc : ∀ p : ℕ, p.Prime → ∃ v : Fin 2 → B ⧸ Ideal.span {(p : B)},
      Algebra.adjoin ℤ (Set.range v) = ⊤) :
    ∃ v : Fin 2 → B, Algebra.adjoin ℤ (Set.range v) = ⊤ :=
  intermediateOrder_generators_of_quotients (by decide) (by decide) S (by omega)
    B hB hI le_rfl hloc

end RSF
