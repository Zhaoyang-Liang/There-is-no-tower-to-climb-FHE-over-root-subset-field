import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # An irreducibility criterion using the complex roots and the constant coefficient -/

namespace RSFBase
open Polynomial

private theorem prod_norm_gt_one (s : Multiset ℂ) (hne : s ≠ 0)
    (h : ∀ z ∈ s, 1 < ‖z‖) : 1 < ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact (hne rfl).elim
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha : 1 < ‖a‖ := h a (by simp)
    have hs : 1 ≤ ‖s.prod‖ := by
      by_cases hs : s = 0
      · simp [hs]
      · exact (ih hs (fun z hz => h z (Multiset.mem_cons_of_mem hz))).le
    exact one_lt_mul_of_lt_of_le ha hs

/-- If all roots lie strictly outside the unit disk, a monic integer polynomial
with unit constant term has degree zero. -/
theorem degree_zero_of_unit_constant {p : ℤ[X]} (hp : p.Monic)
    (hunit : IsUnit (p.coeff 0)) (hroots : ∀ z : ℂ, aeval z p = 0 → 1 < ‖z‖) :
    p.natDegree = 0 := by
  let q := p.map (algebraMap ℤ ℂ)
  have hm : q.Monic := hp.map _
  have hs := IsAlgClosed.splits q
  have he : ‖q.coeff 0‖ = 1 := by
    unfold q
    rw [coeff_map]
    rcases Int.isUnit_iff.mp hunit with hu | hu <;> simp [hu]
  rw [hs.coeff_zero_eq_prod_roots_of_monic hm, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul] at he
  have hr : q.roots = 0 := by
    by_contra hne
    apply (ne_of_gt (prod_norm_gt_one q.roots hne ?_)) he
    intro z hz
    apply hroots z
    rw [← eval_map_algebraMap]
    exact (mem_roots hm.ne_zero).mp hz
  rw [← hp.natDegree_map (algebraMap ℤ ℂ), hs.natDegree_eq_card_roots, hr, Multiset.card_zero]

/-- A monic integer polynomial with irreducible constant term and no complex
root in the closed unit disk is irreducible over the rationals. -/
theorem irreducible_rat_of_roots_outside {p : ℤ[X]} (hp : p.Monic)
    (hc : Irreducible (p.coeff 0)) (hroots : ∀ z : ℂ, aeval z p = 0 → 1 < ‖z‖) :
    Irreducible (p.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive).mp
  refine hp.irreducible_iff_natDegree.mpr ⟨?_, ?_⟩
  · rintro rfl
    exact hc.not_isUnit (by simp)
  intro f g hf hg heq
  have hc0 : p.coeff 0 = f.coeff 0 * g.coeff 0 := by
    rw [← heq]
    exact map_mul constantCoeff f g
  rcases hc.isUnit_or_isUnit hc0 with h | h
  · left
    apply degree_zero_of_unit_constant hf h
    intro z hz
    exact hroots z (by rw [← heq, map_mul, hz, zero_mul])
  · right
    apply degree_zero_of_unit_constant hg h
    intro z hz
    exact hroots z (by rw [← heq, map_mul, hz, mul_zero])

end RSFBase
