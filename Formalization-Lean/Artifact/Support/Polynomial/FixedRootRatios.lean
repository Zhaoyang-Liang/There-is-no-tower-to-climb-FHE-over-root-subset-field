import Artifact.Support.Polynomial.RootRatios

/-! # Trinomial roots fixed by a power map in an arbitrary field -/

namespace RSFBase
open Polynomial

variable {L : Type*} [Field L] {q m : ℕ} {a : L} {s : Set L}

/-- The order of the ambient field is irrelevant. Both the selected roots and
their pairwise ratios lie among the at most q roots of X^q - X. -/
theorem ncard_trinomial_pow_fixed (hq : 2 ≤ q) (hm : 0 < m) (ha : a ≠ 0)
    (hs : ∀ x ∈ s, x ^ m = x - a) (hfix : ∀ x ∈ s, x ^ q = x) :
    s.ncard * (s.ncard - 1) ≤ q - 2 := by
  let f : L[X] := X ^ q - X
  have hd : f.natDegree = q := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow, natDegree_X]
    exact hq
  have hne : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    omega
  have mem : ∀ x : L, x ^ q = x → x ∈ f.rootSet L := by
    intro x hx
    apply mem_rootSet.mpr
    refine ⟨hne, ?_⟩
    unfold f
    rw [map_sub, map_pow, aeval_X, hx, sub_self]
  have hsub : ({0, 1} : Set L) ⊆ f.rootSet L := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact mem 0 (zero_pow (by omega))
    · rw [Set.mem_singleton_iff] at hx
      exact hx.symm ▸ mem 1 (one_pow _)
  have hx0 : ∀ x ∈ s, x ≠ 0 := by
    rintro _ hx rfl
    have h := hs _ hx
    rw [zero_pow hm.ne', zero_sub, zero_eq_neg] at h
    exact ha h
  have hmapp : Set.MapsTo (fun z : L × L => z.1 / z.2) s.offDiag
      (f.rootSet L \ {0, 1}) := by
    intro z hz
    obtain ⟨hx, hy, hxy⟩ := Set.mem_offDiag.mp hz
    have hy0 := hx0 _ hy
    refine ⟨mem _ ?_, fun h => (Set.mem_insert_iff.mp h).elim (div_ne_zero (hx0 _ hx) hy0)
      (fun he => hxy ((div_eq_one_iff_eq hy0).mp (Set.mem_singleton_iff.mp he)))⟩
    rw [div_pow, hfix _ hx, hfix _ hy]
  have hf := f.rootSet_finite L
  have hsf : s.Finite := hf.subset fun x hx => mem x (hfix _ hx)
  have h := Set.ncard_le_ncard_of_injOn _ hmapp (trinomial_ratio_injOn hm ha hs) hf.sdiff
  rw [ncard_offDiag_eq s hsf, Set.ncard_sdiff hsub, Set.ncard_pair zero_ne_one] at h
  exact h.trans (Nat.sub_le_sub_right ((f.ncard_rootSet_le L).trans_eq hd) _)

end RSFBase
