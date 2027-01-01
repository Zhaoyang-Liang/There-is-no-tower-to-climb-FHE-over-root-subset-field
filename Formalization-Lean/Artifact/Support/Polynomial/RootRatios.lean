import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination

/-! # Ratios of distinct roots of X^m - X + a -/

namespace RSFBase

open Polynomial

theorem ncard_offDiag_eq {ι : Type*} (s : Set ι) (hs : s.Finite) :
    s.offDiag.ncard = s.ncard * (s.ncard - 1) := by
  classical
  have he : s.offDiag = (hs.toFinset.offDiag : Set (ι × ι)) := by
    ext p
    simp only [Set.mem_offDiag, Finset.mem_coe, Finset.mem_offDiag, Set.Finite.mem_toFinset]
  rw [he, Set.ncard_coe_finset, Finset.offDiag_card, Set.ncard_eq_toFinset_card s hs,
    Nat.mul_sub, Nat.mul_one]

variable {F : Type*} [Field F] {a : F} {m : ℕ} {s : Set F}

/-- A ratio of distinct roots determines its denominator. In particular the
coefficient of the denominator cannot vanish for such a ratio. -/
theorem trinomial_ratio_identity (ha : a ≠ 0) {x y t : F} (hx : x ^ m = x - a)
    (hy : y ^ m = y - a) (hne : x ≠ y) (ht : t * y = x) :
    (t ^ m - t) * y = a * (t ^ m - 1) ∧ t ^ m - t ≠ 0 := by
  have h : (t ^ m - t) * y = a * (t ^ m - 1) := by
    have e : (t * y) ^ m = t * y - a := by rw [ht, hx]
    rw [mul_pow, hy] at e
    linear_combination e
  refine ⟨h, fun hz => ?_⟩
  rw [hz, zero_mul] at h
  have ht1 := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left ha)
  have ht' : t = 1 := (sub_eq_zero.mp hz).symm.trans ht1
  exact hne (ht.symm.trans (by rw [ht', one_mul]))

private theorem solution_ne_zero (hm : 0 < m) (ha : a ≠ 0)
    {x : F} (hx : x ^ m = x - a) : x ≠ 0 := by
  rintro rfl
  rw [zero_pow hm.ne', zero_sub, zero_eq_neg] at hx
  exact ha hx

/-- The ordered pairs of distinct roots inject into the field through their ratios. -/
theorem trinomial_ratio_injOn (hm : 0 < m) (ha : a ≠ 0) (hs : ∀ x ∈ s, x ^ m = x - a) :
    Set.InjOn (fun z : F × F => z.1 / z.2) s.offDiag := by
  rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv he
  obtain ⟨hx, hy, hne⟩ := Set.mem_offDiag.mp hxy
  obtain ⟨hu, hv, hne'⟩ := Set.mem_offDiag.mp huv
  let t := x / y
  have ht : t * y = x := div_mul_cancel₀ _ (solution_ne_zero hm ha (hs _ hy))
  have ht' : t * v = u := by
    change x / y = u / v at he
    exact (congrArg (· * v) he).trans (div_mul_cancel₀ _ (solution_ne_zero hm ha (hs _ hv)))
  obtain ⟨h, hn⟩ := trinomial_ratio_identity ha (hs _ hx) (hs _ hy) hne ht
  have h' := (trinomial_ratio_identity ha (hs _ hu) (hs _ hv) hne' ht').1
  have hyv : y = v := mul_left_cancel₀ hn (h.trans h'.symm)
  exact Prod.ext (ht.symm.trans ((congrArg (t * ·) hyv).trans ht')) hyv

/-- Ratios are neither zero nor one, leaving at most q-2 ordered pairs. -/
theorem ncard_trinomial_solutions [Finite F] (hm : 0 < m) (ha : a ≠ 0)
    (hs : ∀ x ∈ s, x ^ m = x - a) :
    s.ncard * (s.ncard - 1) ≤ Nat.card F - 2 := by
  have hmapp : Set.MapsTo (fun z : F × F => z.1 / z.2) s.offDiag ({0, 1} : Set F)ᶜ := by
    intro z hz
    obtain ⟨hx, hy, hne⟩ := Set.mem_offDiag.mp hz
    have hx0 := solution_ne_zero hm ha (hs _ hx)
    have hy0 := solution_ne_zero hm ha (hs _ hy)
    exact fun h => (Set.mem_insert_iff.mp h).elim (div_ne_zero hx0 hy0)
      (fun he => hne ((div_eq_one_iff_eq hy0).mp (Set.mem_singleton_iff.mp he)))
  have h := Set.ncard_le_ncard_of_injOn _ hmapp (trinomial_ratio_injOn hm ha hs)
  rwa [ncard_offDiag_eq s (Set.toFinite _), Set.ncard_compl, Set.ncard_pair zero_ne_one] at h

/-- The bound counts distinct roots, without any separability requirement. -/
theorem ncard_trinomial_rootSet [Finite F] (hm : 0 < m) (ha : a ≠ 0) :
    let s := (X ^ m - X + C a : F[X]).rootSet F
    s.ncard * (s.ncard - 1) ≤ Nat.card F - 2 := by
  apply ncard_trinomial_solutions hm ha
  intro x hx
  have h := (mem_rootSet.mp hx).2
  rw [map_add, map_sub, map_pow, aeval_X, aeval_C] at h
  change x ^ m - x + a = 0 at h
  linear_combination h

end RSFBase
