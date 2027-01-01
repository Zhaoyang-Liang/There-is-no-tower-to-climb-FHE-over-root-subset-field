import Artifact.Article.Orders.DivisorCounts
import Artifact.Support.RootSubsetFields.FixedDivisors

/-! # Fixed labelled subsets in odd characteristic -/

namespace RSF
open RootSubsetFields RSFBase Polynomial

variable {ι L : Type*} [Fintype ι] [Field L] {m k p s : ℕ} [CharP L p] {α : ι → L}

/-- Count all labelled k-subsets whose divisor is fixed coefficientwise by
Frobenius to the power s. Both choices of a single copy of a double root
are counted, even though they give the same divisor. -/
theorem trinomial_fixed_subset_count_le_five_sixths
    (hm : 2 ≤ m) (hev : Even m) (hk : 1 ≤ k) (hp : 3 ≤ p) (hs : 1 ≤ s)
    (hα : Nat.card ι ≤ (Set.range α).ncard + 1)
    (hf : subsetPoly α Finset.univ = X ^ m - X + C (2 : L)) :
    6 * {T : Set.powersetCard ι k | ∀ n, (subsetPoly α T.val).coeff n ^ (p ^ s) =
      (subsetPoly α T.val).coeff n}.ncard ≤ 5 * (p ^ s) ^ k := by
  let _ : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero L p).resolve_right (by omega)⟩
  let σ := iterateFrobenius L p s
  let F := σ.eqLocusField (RingHom.id L)
  let S := {T : Set.powersetCard ι k | ∀ n, (subsetPoly α T.val).coeff n ^ (p ^ s) =
    (subsetPoly α T.val).coeff n}
  have hq : 1 < p ^ s := one_lt_pow₀ (by omega) (by omega)
  obtain ⟨hfin, hcard⟩ := finite_frobenius_fixed_field L hq
  let _ : Finite F := hfin
  have h2L : (2 : L) ≠ 0 := by
    rw [← Nat.cast_two, Ne, CharP.cast_eq_zero_iff L p 2]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  have h2 : (2 : F) ≠ 0 := by
    intro h
    exact h2L (by simpa only [_root_.map_ofNat, _root_.map_zero] using congrArg F.subtype h)
  let f := (intTrinomial m).map (algebraMap ℤ F)
  have hf' : f.map F.subtype = subsetPoly α Finset.univ := by
    rw [hf, show f = _ from intTrinomial_map_ring F m, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, _root_.map_ofNat]
  have hσ : (subsetPoly α Finset.univ).map σ = subsetPoly α Finset.univ := by
    rw [hf, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      _root_.map_ofNat]
  obtain ⟨a, ha⟩ := exists_fixed_multiple_root _ σ hσ
  obtain ⟨g, _, hg, h₂, h₁⟩ := exists_subsetPoly_divisor_map hα F f hf' a ha S (fun _ h => h)
  have hN := trinomial_point_count_le_five_sixths (by omega : 0 < m) hev hk h2
    a g hg (fun y _ => h₂ y) (fun y _ => h₁ y)
  rw [Nat.card_coe_set_eq] at hN
  exact hN.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard k))

/-- Removing every shorter-period tuple still leaves more tuples than
the number of fixed labelled subsets. -/
theorem trinomial_fixed_subset_count_add_short_period_lt
    (hm : 2 ≤ m) (hev : Even m) (hk : 2 ≤ k) (hp : 3 ≤ p) (hs : 1 ≤ s)
    (hα : Nat.card ι ≤ (Set.range α).ncard + 1)
    (hf : subsetPoly α Finset.univ = X ^ m - X + C (2 : L)) :
    {T : Set.powersetCard ι k | ∀ n, (subsetPoly α T.val).coeff n ^ (p ^ s) =
      (subsetPoly α T.val).coeff n}.ncard + (∑ j ∈ Finset.Ico 1 s, (p ^ j) ^ k) <
      (p ^ s) ^ k := by
  have hN := trinomial_fixed_subset_count_le_five_sixths hm hev (by omega : 1 ≤ k) hp hs hα hf
  have ht := short_period_sum_lt hp hk s
  omega

end RSF
