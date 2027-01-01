import Artifact.Article.Fields.Trinomial
import Artifact.Support.Polynomial.DivisorCount
import Artifact.Support.Polynomial.RootRatios
import Artifact.Support.Combinatorics.FiberCount
import Artifact.Support.Combinatorics.StableTriples
import Mathlib.FieldTheory.Finiteness

/-! # Finite field divisor and root counts for the integral trinomial -/

namespace RSF
open Polynomial RSFBase

theorem intTrinomial_map_ring (R : Type*) [CommRing R] (m : ℕ) :
    (intTrinomial m).map (algebraMap ℤ R) = X ^ m - X + C (2 : R) := by
  unfold intTrinomial
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]

variable {F : Type*} [Field F] [Finite F] {m k : ℕ}

/-- Over a field of odd characteristic reflection separates the divisors of
the trinomial from their images. The second bound works for any linear factor. -/
theorem trinomial_divisor_counts (hm : 0 < m) (hev : Even m) (hk : 1 ≤ k) (h2 : (2 : F) ≠ 0) :
    let f := (intTrinomial m).map (algebraMap ℤ F)
    (monicDivisorsOfDegree f k).ncard ≤ Nat.card F ^ k / 2 ∧
      ∀ a : F, {p ∈ monicDivisorsOfDegree f k | X - C a ∣ p}.ncard ≤ Nat.card F ^ (k - 1) := by
  intro f
  refine ⟨ncard_monicDivisorsOfDegree_le_half f hk ?_,
    fun a => ncard_monicDivisorsOfDegree_linear f a hk⟩
  unfold f
  rw [intTrinomial_map_ring]
  exact trinomial_coprime_comp_neg_X hm hev h2 h2

/-- The root-pair ratio bound also applies over every finite extension. -/
theorem trinomial_root_pair_count (hm : 0 < m) (h2 : (2 : F) ≠ 0) :
    let a := ((intTrinomial m).map (algebraMap ℤ F)).rootSet F
    a.ncard * (a.ncard - 1) ≤ Nat.card F - 2 := by
  rw [intTrinomial_map_ring]
  exact ncard_trinomial_rootSet hm h2

theorem trinomial_root_pair_count_74 (h2 : (2 : F) ≠ 0) :
    let a := ((intTrinomial 74).map (algebraMap ℤ F)).rootSet F
    a.ncard * (a.ncard - 1) ≤ Nat.card F - 2 :=
  trinomial_root_pair_count (by decide) h2

private theorem card_ge_three_of_two_ne_zero (h2 : (2 : F) ≠ 0) : 3 ≤ Nat.card F := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.two_lt_card_iff.mpr ⟨2, 0, 1, h2, by
    rw [← one_add_one_eq_two]
    simp, zero_ne_one⟩

omit [Finite F] in
/-- The root counts over the quadratic and cubic extensions of a finite
field satisfy the same ratio bound with the appropriate cardinality. -/
theorem trinomial_root_pair_count_extension (hm : 0 < m) (h2 : (2 : F) ≠ 0)
    {E : Type*} [Field E] [Finite E] [Algebra F E] {d : ℕ} (hd : Module.finrank F E = d) :
    let a := ((intTrinomial m).map (algebraMap ℤ E)).rootSet E
    a.ncard * (a.ncard - 1) ≤ Nat.card F ^ d - 2 := by
  have h2' : (2 : E) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap F E)).mpr h2
  rw [← hd, ← Module.natCard_eq_pow_finrank]
  exact trinomial_root_pair_count hm h2'

/-- Given the orbit classification of stable triples and the short-period
bound, the degree-74 trinomial admits enough pairs of full period. -/
theorem trinomial_74_stableTripleBound_add_short_period_lt
    {E K : Type*} [Field E] [Finite E] [Algebra F E] [Field K] [Finite K] [Algebra F K]
    {p s N t : ℕ} [CharP F p] (hp : 3 ≤ p) (hs : 1 ≤ s) (hq : Nat.card F = p ^ s)
    (hE : Module.finrank F E = 2) (hK : Module.finrank F K = 3)
    (hN : N ≤ stableTripleBound
      (((intTrinomial 74).map (algebraMap ℤ F)).rootSet F).ncard
      (((intTrinomial 74).map (algebraMap ℤ E)).rootSet E).ncard
      (((intTrinomial 74).map (algebraMap ℤ K)).rootSet K).ncard)
    (ht : t ≤ ∑ j ∈ Finset.Ico 1 s, (p ^ j) ^ 2) : N + t < (p ^ s) ^ 2 := by
  have h2 : (2 : F) ≠ 0 := by
    rw [← Nat.cast_two, Ne, CharP.cast_eq_zero_iff F p 2]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  refine stableTripleBound_add_short_period_lt hp hs ?_ ?_ ?_ hN ht
  · rw [← hq]
    exact trinomial_root_pair_count_74 h2
  · rw [← hq]
    exact trinomial_root_pair_count_extension (by decide) h2 hE
  · rw [← hq]
    exact trinomial_root_pair_count_extension (by decide) h2 hK

/-- The two fiber-size bounds for the divisor map imply the five-sixths
estimate. Its image need not exhaust all monic divisors. -/
theorem trinomial_point_count_le_five_sixths
    (hm : 0 < m) (hev : Even m) (hk : 1 ≤ k) (h2 : (2 : F) ≠ 0)
    {A : Type*} [Finite A] (a : F) (g : A → F[X])
    (hg : ∀ x, g x ∈ monicDivisorsOfDegree ((intTrinomial m).map (algebraMap ℤ F)) k)
    (h₂ : ∀ y ∈ monicDivisorsOfDegree ((intTrinomial m).map (algebraMap ℤ F)) k,
      {x | g x = y}.ncard ≤ 2)
    (h₁ : ∀ y ∈ monicDivisorsOfDegree ((intTrinomial m).map (algebraMap ℤ F)) k,
      ¬ X - C a ∣ y → {x | g x = y}.ncard ≤ 1) :
    6 * Nat.card A ≤ 5 * Nat.card F ^ k := by
  obtain ⟨hd, he⟩ := trinomial_divisor_counts hm hev hk h2
  have hn := card_le_ncard_add_of_fibers (finite_monicDivisorsOfDegree _ _)
    (fun y => X - C a ∣ y) g hg h₂ h₁
  exact point_count_le_five_sixths (card_ge_three_of_two_ne_zero h2) hk
    (by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hd) (he a) hn

end RSF
