import Artifact.Article.Certificates.RowCheck
import Artifact.Article.Fields.RootResidual

/-! # From integer node certificates to a labeling of the complex roots -/

namespace RSF.RowCheck

open RSFBase.GaussianBounds

private theorem nodeDen_pos : 0 < R := by
  unfold R
  exact pow_pos (by decide) _

/-- Clearing the denominator in the trinomial costs R^(m+1). -/
theorem scaled_residual (m : ℕ) (a : GaussianInt) :
    scaled (residual m a) (R ^ (m + 1)) = scaled a R ^ m - scaled a R + 2 := by
  have hR : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr nodeDen_pos.ne'
  simp only [scaled, residual, map_add, map_sub, map_mul, map_natCast, map_ofNat, map_pow,
    Nat.cast_pow, Nat.cast_mul, pow_succ, div_pow]
  field_simp

theorem nodeOK.bounds {m : ℕ} {a : GaussianInt} (h : nodeOK m a) :
    1 ≤ ‖scaled a R‖ ∧ ‖scaled a R‖ ≤ 2 ∧
    ‖scaled a R ^ m - scaled a R + 2‖ ≤ 1 / 10 ^ 20 := by
  refine ⟨?_, ?_, ?_⟩
  · have hn := le_norm_scaled (x := a) (p := 1) (q := 1) nodeDen_pos (by decide)
      (by simpa only [Nat.cast_one, one_mul, one_pow] using h.1)
    simpa only [Nat.cast_one, div_one] using hn
  · have hn := norm_scaled_le (x := a) (p := 2) (q := 1) nodeDen_pos (by decide)
      (by simpa only [Nat.cast_one, Nat.cast_ofNat, one_mul, one_pow] using h.2.1)
    simpa only [Nat.cast_one, Nat.cast_ofNat, div_one] using hn
  · rw [← scaled_residual]
    have hn := norm_scaled_le (x := residual m a) (p := 1) (q := 10 ^ 20)
      (pow_pos nodeDen_pos (m + 1)) (pow_pos (by decide) _)
      (by simpa only [Nat.cast_one, one_mul] using h.2.2)
    simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hn

theorem apart.lower {a b : GaussianInt} (h : apart a b) :
    1 / 100 ≤ ‖scaled a R - scaled b R‖ := by
  rw [← scaled_sub]
  have hn := le_norm_scaled (x := a - b) (p := 1) (q := 100) nodeDen_pos (by decide)
    (by simpa only [apart, Nat.cast_one, Nat.cast_ofNat, one_mul] using h)
  simpa only [Nat.cast_one, Nat.cast_ofNat] using hn

/-- The upper-triangular separation checks and the individual residual
checks suffice to locate each of the m different roots exactly once. -/
theorem nodes_close {m : ℕ} (hm : 2 ≤ m) (hM : m ≤ 74) (z : Fin m → GaussianInt)
    (hn : ∀ i, nodeOK m (z i)) (hs : ∀ i j, i < j → apart (z i) (z j)) :
    ∃ e : Fin m ≃ ComplexRoots m, ∀ i,
      ‖(e i).val - scaled (z i) R‖ ≤ 1 / 10 ^ 18 ∧ ‖scaled (z i) R‖ ≤ 2 := by
  have hsep (i j : Fin m) (hij : i ≠ j) : 1 / 100 ≤ ‖scaled (z i) R - scaled (z j) R‖ := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hs i j h).lower
    · rw [norm_sub_rev]
      exact (hs j i h).lower
  obtain ⟨e, he⟩ := certify_trinomial_nodes hm hM (fun i => scaled (z i) R)
    (fun i => (hn i).bounds.1) (fun i => (hn i).bounds.2.2) hsep
  exact ⟨e, fun i => ⟨he i, (hn i).bounds.2.1⟩⟩

end RSF.RowCheck
