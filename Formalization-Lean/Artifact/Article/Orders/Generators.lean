import Artifact.Article.Orders.LocalGeneration
import Artifact.Article.Orders.FixedSubsetCounts
import Artifact.Article.Orders.ReducedRoots
import Artifact.Article.Orders.PowerTwoGenerators
import Artifact.Article.Orders.TripleGenerators
import Artifact.Article.Orders.BinaryTripleCounts
import Artifact.Support.RootSubsetFields.QuotientGenerators
import Artifact.Support.RootSubsetFields.StableTrinomialTriples

/-! # Number of ring generators for every intermediate order -/

namespace RSF
open RSFBase RootSubsetFields Polynomial

variable {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (A : Subalgebra ℤ (rootField (trinomial m) T))
    (hA : coefficientRing (root (trinomial m)) T ≤ A)
    (hO : A ≤ integralClosure ℤ (rootField (trinomial m) T))

include hm hev hA hO in
/-- The only input left at a prime is a count on the labelled roots of
the trinomial in the algebraic closure of the prime field. -/
theorem intermediateOrder_mod_generators_of_count
    (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 0 < r)
    (hcount : ∀ β : Roots (trinomial m) → AlgebraicClosure (ZMod p),
      subsetPoly β Finset.univ = X ^ m - X + C (2 : AlgebraicClosure (ZMod p)) →
      ∀ s : ℕ, 0 < s → {U : Set.powersetCard (Roots (trinomial m)) T.card |
        ∀ n, (subsetPoly β U.val).coeff n ^ (p ^ s) = (subsetPoly β U.val).coeff n}.ncard +
        ∑ j ∈ Finset.Ico 1 s, (p ^ j) ^ r ≤ (p ^ s) ^ r) :
    ∃ u : Fin r → A ⧸ Ideal.span {(p : A)}, Algebra.adjoin ℤ (Set.range u) = ⊤ := by
  let f := trinomial m
  let _ : f.IsSplittingField ℚ f.SplittingField := Polynomial.IsSplittingField.splittingField f
  let _ : IsGalois ℚ f.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  let _ : NumberField f.SplittingField := NumberField.mk
  obtain ⟨π⟩ := exists_ringOfIntegers_reduction f.SplittingField p
  have hα : ∀ i, IsIntegral ℤ (root f i) := by
    intro i
    refine ⟨_, intTrinomial_monic hm, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ, intTrinomial_map]
    exact (Polynomial.mem_rootSet.mp i.property).2
  let β := reducedRoot (root f) hα π
  have hf : subsetPoly β Finset.univ = X ^ m - X + C 2 := by
    refine (subsetPoly_reducedRoot_eq_map (root f) hα π (intTrinomial m)
      (intTrinomial_all_roots hm).symm).trans ?_
    rw [intTrinomial, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      map_X, map_C, map_ofNat]
  exact quotient_generators_of_fixed_subsets (action f) (acts f) (distinct f)
    (trinomial_full_action hm hev) hα T A hA hO p π hr
    (reducedRoots_ncard hm hev β hf) (hcount β hf)

include hm hev hA hO in
/-- The general bound holds throughout the larger range 2 ≤ k < m. -/
theorem intermediateOrder_generators (hk : 2 ≤ T.card) (hkm : T.card < m) :
    ∃ u : Fin T.card → A, Algebra.adjoin ℤ (Set.range u) = ⊤ := by
  refine intermediateOrder_generators_of_odd_quotients hm hev T A hA hO hk hkm ?_
  intro p hp hodd
  let _ : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    have h := hp.two_le
    have := Nat.odd_iff.mp hodd
    omega
  refine intermediateOrder_mod_generators_of_count hm hev T A hA hO p (by omega) ?_
  intro β hf s hs
  exact (trinomial_fixed_subset_count_add_short_period_lt hm hev hk hp3 hs
    (reducedRoots_ncard hm hev β hf) hf).le

/-- A set of integers representing the possible numbers of unital algebra generators.
Using IsLeast also asserts that the minimum is attained. -/
def generatorCounts (B : Type*) [CommRing B] : Set ℕ :=
  {r | ∃ v : Fin r → B, Algebra.adjoin ℤ (Set.range v) = ⊤}

include hm hev hA hO in
/-- The general and power-of-two clauses, stated for the minimum itself.
The lower bounds hold even for the smaller powers of two. -/
theorem intermediateOrder_generator_bounds (hk : 2 ≤ T.card) (hkm : T.card ≤ m / 2) :
    ∃ μ, IsLeast (generatorCounts A) μ ∧ μ ≤ T.card ∧
      (∀ a : ℕ, m = 2 ^ a →
        Nat.clog m (m.choose T.card) ≤ μ ∧
        (T.card.factorial + T.card.choose 2 < m → μ = T.card)) := by
  classical
  have hu : T.card ∈ generatorCounts A :=
    intermediateOrder_generators hm hev T A hA hO hk (by omega)
  have hex : ∃ r, r ∈ generatorCounts A := ⟨_, hu⟩
  have hl : IsLeast (generatorCounts A) (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩
  refine ⟨_, hl, hl.2 hu, fun a ha => ⟨?_, fun hbig => ?_⟩⟩
  · exact intermediateOrder_powerTwo_clog hm ha T (by omega) (by omega) A hA hO hl.1
  · exact le_antisymm (hl.2 hu)
      (intermediateOrder_powerTwo_card_le hm ha T (by omega) A hA hO hl.1 hk hbig)

/-- At (74,3), pairs suffice for every prime, including the prime two.
The 24 distinct maps into the field of order eight rule out a single generator. -/
theorem intermediateOrder_generator_number_74
    (S : Finset (Roots (trinomial 74))) (hS : S.card = 3)
    (B : Subalgebra ℤ (rootField (trinomial 74) S))
    (hB : coefficientRing (root (trinomial 74)) S ≤ B)
    (hI : B ≤ integralClosure ℤ (rootField (trinomial 74) S)) :
    IsLeast (generatorCounts B) 2 := by
  refine ⟨intermediateOrder_two_generators_74_of_quotients S hS B hB hI ?_,
    fun _ h => intermediateOrder_triples74_two_le S hS B hB hI h⟩
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  refine intermediateOrder_mod_generators_of_count (by decide) (by decide) S B hB hI p
    (by decide) ?_
  intro β hf s hs
  rw [hS]
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact (binary_fixed_triples_add_short_period_lt β hf
      (reducedRoots_injective_char_two (by decide) β hf) (root_count (by decide)) hs).le
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact (stable_trinomial_triples_add_short_period_lt hp3 hs (by decide : 0 < 74)
      (reducedRoots_ncard (by decide) (by decide) β hf) hf).le

end RSF
