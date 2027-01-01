import Artifact.Support.Combinatorics.Reversal
import Artifact.Article.Orders.CenterIndex
import Artifact.Article.Fields.SectorUnique

/-! # Labelling all complex roots by their centers -/

noncomputable section
namespace RSF

open Polynomial Complex
open scoped Real ComplexConjugate

variable {m : ℕ} {z w : ℂ}

theorem root_equation_conj (hz : z ^ m - z + 2 = 0) :
    conj z ^ m - conj z + 2 = 0 := by
  simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using
    congrArg (starRingEnd ℂ) hz

private theorem roots_two_sum (hz : z ^ 2 - z + 2 = 0) (hw : w ^ 2 - w + 2 = 0)
    (hne : z ≠ w) : z + w = 1 := by
  have h : (z - w) * (z + w - 1) = 0 := by linear_combination hz - hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))

/-- The two quadratic roots are conjugate and have distinct centers. -/
theorem quadratic_sector_unique (hz : z ^ 2 - z + 2 = 0) (hw : w ^ 2 - w + 2 = 0)
    (hc : sectorCenter 2 z = sectorCenter 2 w) : z = w := by
  by_contra hne
  have hn : z ≠ conj z := fun h =>
    root_not_real le_rfl even_two hz (Complex.conj_eq_iff_im.mp h.symm)
  have hconj : w = conj z :=
    add_left_cancel ((roots_two_sum hz hw hne).trans
      (roots_two_sum hz (root_equation_conj hz) hn).symm)
  rw [hconj, sectorCenter_conj le_rfl even_two hz] at hc
  have hi := Complex.conj_eq_iff_im.mp hc.symm
  have hre := congrArg Complex.re (sectorCenter_pow le_rfl even_two hz)
  simp only [pow_two, mul_re, hi, neg_re, one_re] at hre
  nlinarith [sq_nonneg (sectorCenter 2 z).re]

/-- Lean's complex root set, with distinct elements. -/
abbrev ComplexRoots (m : ℕ) := ↥((trinomial m).rootSet ℂ)

theorem complexRoot_equation (z : ComplexRoots m) : z.val ^ m - z.val + 2 = 0 := by
  have hz := (Polynomial.mem_rootSet.mp z.property).2
  simp only [trinomial, map_add, map_sub, map_pow, aeval_X, aeval_C] at hz
  norm_num at hz
  exact hz

theorem card_complexRoots (hm : 2 ≤ m) : Fintype.card (ComplexRoots m) = m :=
  (Polynomial.card_rootSet_eq_natDegree (trinomial_irreducible hm).separable
    (IsAlgClosed.splits _)).trans (trinomial_degree hm)

theorem labeling_of_unique (hm : 2 ≤ m) (hev : Even m)
    (hu : ∀ {z w : ℂ}, z ^ m - z + 2 = 0 → w ^ m - w + 2 = 0 →
      sectorCenter m z = sectorCenter m w → z = w) :
    ∃ f : Fin m ≃ ComplexRoots m, ∀ i, sectorCenter m (f i).val = indexedCenter i := by
  have h (x : ComplexRoots m) : ∃ i : Fin m, sectorCenter m x.val = indexedCenter i :=
    exists_indexedCenter (by omega) (sectorCenter_pow hm hev (complexRoot_equation x))
  choose g hg using h
  have hinj : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    exact hu (complexRoot_equation x) (complexRoot_equation y) (by rw [hg, hg, he])
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hinj, by rw [card_complexRoots hm, Fintype.card_fin]⟩)
  refine ⟨e.symm, fun i => (hg _).trans ?_⟩
  exact congrArg indexedCenter (e.apply_symm_apply i)

theorem sector_unique (hm : 2 ≤ m) (hev : Even m)
    (hz : z ^ m - z + 2 = 0) (hw : w ^ m - w + 2 = 0)
    (he : sectorCenter m z = sectorCenter m w) : z = w := by
  by_cases h : m = 2
  · subst m
    exact quadratic_sector_unique hz hw he
  · have hm4 : 4 ≤ m := by obtain ⟨k, hk⟩ := hev; omega
    exact sectorCenter_injective_of_four_le hm4 hev hz hw he

/-- Every root occurs once. Reversing the zero-based index conjugates the root.
None is real, so the m indices form m/2 conjugate pairs. -/
theorem rootLocations (hm : 2 ≤ m) (hev : Even m) :
    ∃ f : Fin m ≃ ComplexRoots m, ∀ i : Fin m,
      let z := (f i).val
      z.im ≠ 0 ∧
      conj z = (f i.rev).val ∧
      z = indexedCenter i * exp (log (2 - z) / m) ∧
      (1 < ‖z‖ ∧ ‖z‖ < (4 : ℝ) ^ ((1 : ℝ) / m)) ∧
      |arg (z / indexedCenter i)| < π / (2 * m) := by
  obtain ⟨f, hf⟩ := labeling_of_unique hm hev (sector_unique hm hev)
  refine ⟨f, fun i => ?_⟩
  have hz := complexRoot_equation (f i)
  refine ⟨root_not_real hm hev hz, ?_, ?_, root_radius hm hev hz, ?_⟩
  · apply sector_unique hm hev (root_equation_conj hz) (complexRoot_equation (f i.rev))
    rw [sectorCenter_conj hm hev hz, hf, hf, indexedCenter_rev]
  · rw [← hf i]
    exact root_exp_sector _ _
  · rw [← hf i]
    exact sectorCenter_arg hm hev hz

/-- An explicit partition of the root set into exactly m/2 nonreal conjugate pairs. -/
theorem conjugatePairs (hm : 2 ≤ m) (hev : Even m) :
    ∃ g : Fin (m / 2) × Bool ≃ ComplexRoots m, ∀ i,
      (g (i, false)).val.im ≠ 0 ∧ conj (g (i, false)).val = (g (i, true)).val := by
  obtain ⟨e, he⟩ := RSFBase.reversal_pairs hev
  obtain ⟨f, hf⟩ := rootLocations hm hev
  refine ⟨e.trans f, fun i => ⟨(hf _).1, ?_⟩⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, he]
  exact (hf _).2.1

end RSF
