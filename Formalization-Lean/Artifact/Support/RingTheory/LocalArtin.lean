import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Ring.GeomSum

/-! # Lifting generators from the residue field of a short finite local ring -/

namespace RSFBase
open IsLocalRing

variable {B : Type*} [CommRing B] [IsLocalRing B]

/-- A nonzero element of the maximal ideal detects distinct residues. -/
private theorem residue_eq_of_mul_eq {d x y : B} (hd : d ≠ 0) (he : d * x = d * y) :
    residue B x = residue B y := by
  by_contra h
  have hu : IsUnit (x - y) :=
    (residue_ne_zero_iff_isUnit _).mp (by rw [map_sub]; exact sub_ne_zero.mpr h)
  exact hd (hu.mul_left_eq_zero.mp (by rw [mul_sub, he, sub_self]))

variable [Finite B]

/-- A section of the residue map and a nonzero element of the maximal ideal
give a bijection from two copies of the residue field onto the local ring. -/
theorem residue_pair_bijective (hcard : Nat.card B ≤ Nat.card (ResidueField B) ^ 2)
    {d : B} (hd : d ≠ 0) (hd₀ : residue B d = 0)
    (r : ResidueField B → B) (hr : ∀ x, residue B (r x) = x) :
    Function.Bijective (fun x : ResidueField B × ResidueField B => r x.1 + d * r x.2) := by
  apply Function.Injective.bijective_of_nat_card_le
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    change r x + d * r y = r x' + d * r y' at h
    have hx := congrArg (residue B) h
    simp only [map_add, map_mul, hr, hd₀, zero_mul, add_zero] at hx
    subst x'
    have hy := residue_eq_of_mul_eq hd (add_left_cancel h)
    rw [hr, hr] at hy
    exact Prod.ext rfl hy
  · simpa [Nat.card_prod, pow_two] using hcard

/-- The cardinality bound forces the maximal ideal to have square zero.
No assumption on the characteristic of the local ring is needed. -/
theorem maximalIdeal_sq_eq_bot_of_card
    (hcard : Nat.card B ≤ Nat.card (ResidueField B) ^ 2) :
    maximalIdeal B ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro d hd x hx
  rw [Ideal.mem_bot]
  rw [← residue_eq_zero_iff] at hd hx
  by_cases hd' : d = 0
  · rw [hd', zero_mul]
  choose s hs using (residue_surjective (R := B))
  let r (a : ResidueField B) := s a - s 0
  have hr (a) : residue B (r a) = a := by simp only [r, map_sub, hs, sub_zero]
  have hr₀ : r 0 = 0 := sub_self _
  obtain ⟨⟨a, b⟩, hab⟩ := (residue_pair_bijective hcard hd' hd r hr).surjective (d * x)
  change r a + d * r b = d * x at hab
  have ha := congrArg (residue B) hab
  simp only [map_add, map_mul, hr, hd, zero_mul, add_zero] at ha
  subst a
  rw [hr₀, zero_add] at hab
  have hb := residue_eq_of_mul_eq hd' hab
  rw [hr, hx] at hb
  rw [← hab, hb, hr₀, mul_zero]

/-- qth powers depend only on the residue class. This follows by factoring
the difference of powers and using the vanishing of q in the residue field. -/
theorem pow_card_residue_eq_of_card (hcard : Nat.card B ≤ Nat.card (ResidueField B) ^ 2)
    {x y : B} (hxy : residue B x = residue B y) :
    x ^ Nat.card (ResidueField B) = y ^ Nat.card (ResidueField B) := by
  let q := Nat.card (ResidueField B)
  have hsum : residue B (∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i)) = 0 := by
    rw [map_sum]
    calc
      _ = ∑ _i ∈ Finset.range q, (residue B y) ^ (q - 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_mul, map_pow, map_pow, hxy, ← pow_add,
          Nat.add_sub_of_le (show i ≤ q - 1 by have := Finset.mem_range.mp hi; omega)]
      _ = 0 := by rw [Finset.sum_const, Finset.card_range]; exact card_nsmul_eq_zero'
  rw [← sub_eq_zero, ← geom_sum₂_mul, ← Ideal.mem_bot (R := B),
    ← maximalIdeal_sq_eq_bot_of_card hcard, pow_two]
  exact Ideal.mul_mem_mul ((residue_eq_zero_iff _).mp hsum)
    ((residue_eq_zero_iff _).mp (by rw [map_sub, hxy, sub_self]))

omit [Finite B] in
/-- Lifts of a generating tuple always generate a subalgebra mapping onto the residue field. -/
theorem exists_mem_adjoin_of_residue {ι : Type*} {u : ι → ResidueField B}
    (hu : Algebra.adjoin ℤ (Set.range u) = ⊤) {v : ι → B}
    (hv : ∀ i, residue B (v i) = u i) (x : ResidueField B) :
    ∃ y ∈ Algebra.adjoin ℤ (Set.range v), residue B y = x := by
  let f := (residue B).toIntAlgHom
  have he : f ∘ v = u := funext hv
  have hm : (Algebra.adjoin ℤ (Set.range v)).map f = ⊤ := by
    rw [AlgHom.map_adjoin, ← Set.range_comp, he]
    exact hu
  change ∃ y ∈ Algebra.adjoin ℤ (Set.range v), f y = x
  rw [← Subalgebra.mem_map, hm]
  trivial

/-- A prescribed nonempty generating family in the residue field lifts to
a generating family of the same size. Only one coordinate needs to change. -/
theorem exists_generating_lifts_at {ι : Type*} (i₀ : ι)
    (hcard : Nat.card B ≤ Nat.card (ResidueField B) ^ 2)
    (u : ι → ResidueField B) (hu : Algebra.adjoin ℤ (Set.range u) = ⊤) :
    ∃ v : ι → B, (∀ i, residue B (v i) = u i) ∧ Algebra.adjoin ℤ (Set.range v) = ⊤ := by
  classical
  choose w hw using fun i => (residue_surjective (R := B)) (u i)
  by_cases hinj : Function.Injective (residue B)
  · refine ⟨w, hw, top_unique (fun x _ => ?_)⟩
    obtain ⟨y, hy, he⟩ := exists_mem_adjoin_of_residue hu hw (residue B x)
    exact hinj he ▸ hy
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hinj
  let d := x - y
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hd₀ : residue B d = 0 := by rw [show d = x - y from rfl, map_sub, hxy, sub_self]
  let q := Nat.card (ResidueField B)
  let : Finite (ResidueField B) := Finite.of_surjective _ (residue_surjective (R := B))
  let := Fintype.ofFinite (ResidueField B)
  have hq (a : ResidueField B) : a ^ q = a := by
    unfold q
    rw [Nat.card_eq_fintype_card, FiniteField.pow_card]
  let v := Function.update w i₀ (w i₀ ^ q + d)
  have hv (i) : residue B (v i) = u i := by
    by_cases hi : i = i₀
    · subst i
      simp only [v, Function.update_self, map_add, map_pow, hw, hd₀, hq, add_zero]
    · simp only [v, Function.update_of_ne hi, hw]
  let A := Algebra.adjoin ℤ (Set.range v)
  have hv₀ : v i₀ ∈ A := Algebra.subset_adjoin (Set.mem_range_self _)
  have hdA : d ∈ A := by
    have he : v i₀ ^ q = w i₀ ^ q :=
      pow_card_residue_eq_of_card hcard ((hv i₀).trans (hw i₀).symm)
    have he' : v i₀ - v i₀ ^ q = d := by
      rw [he]
      simp only [v, Function.update_self, add_sub_cancel_left]
    exact he' ▸ A.sub_mem hv₀ (A.pow_mem hv₀ q)
  choose r hr hr' using exists_mem_adjoin_of_residue hu hv
  refine ⟨v, hv, top_unique fun b _ => ?_⟩
  obtain ⟨z, rfl⟩ := (residue_pair_bijective hcard hd hd₀ r hr').surjective b
  exact A.add_mem (hr z.1) (A.mul_mem hdA (hr z.2))

theorem exists_generating_lifts {k : ℕ} (hk : 0 < k)
    (hcard : Nat.card B ≤ Nat.card (ResidueField B) ^ 2)
    (u : Fin k → ResidueField B) (hu : Algebra.adjoin ℤ (Set.range u) = ⊤) :
    ∃ v : Fin k → B, (∀ i, residue B (v i) = u i) ∧ Algebra.adjoin ℤ (Set.range v) = ⊤ :=
  exists_generating_lifts_at ⟨0, hk⟩ hcard u hu

end RSFBase
