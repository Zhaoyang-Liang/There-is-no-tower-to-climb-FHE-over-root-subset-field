import Artifact.Article.Bases.DerivativeRatio
import Artifact.Article.Fields.RootDistanceOffsets
import Artifact.Support.Analysis.RadialLower
import Artifact.Support.Combinatorics.OffsetFamily
import Artifact.Support.RootSubsetFields.TupleRadial

/-! # A lower bound for the norm of extension to ordered tuples

Use the first half of the cycle. A fixed initial block supplies the
negative powers of the short distances, and separated free offsets supply
the remaining powers through their number of choices.
-/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Matrix
open scoped Matrix.Norms.L2Operator

variable {m k : ℕ}

/-- Number of indices chosen freely for each lower-bound subset. -/
def freeOffsets (k : ℕ) : ℕ := k - 1 - (k - 1) / 2

private theorem freeOffsets_le (hk : 2 ≤ k) : freeOffsets k ≤ k.choose 2 := by
  rw [← sum_initial_radial_exponents_add_tail hk]
  exact Nat.le_add_left _ _

/-- Uniform squared entry constant for the separated family. -/
def offsetEntryConstant (k : ℕ) : ℝ :=
  ((1 / 10 : ℝ) ^ (2 * k) * (1 / (32 * (k : ℝ))) ^ (2 * ((k - 1) * (k - 2)))) *
    (1 / (16 * (k : ℝ))) ^ (4 * k * (k - 1))

theorem offsetEntryConstant_pos (hk : 2 ≤ k) : 0 < offsetEntryConstant k := by
  have hk' : 0 < k := by omega
  unfold offsetEntryConstant
  positivity

/-- A single entry for each choice of free offsets. -/
theorem tupleExtension_offset_entries [NeZero m]
    (hm : 2 ≤ m) (hev : Even m) (hk : 2 ≤ k) (hb : 8 * k ≤ m)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i) :
    ∃ T : (Fin (freeOffsets k) → Fin (m / (4 * k))) → Set.powersetCard (Fin m) k,
      Function.Injective T ∧ ∀ u, offsetEntryConstant k *
        (m : ℝ) ^ (k.choose 2 - freeOffsets k) ≤ ‖tupleExtension k v (fun _ => 0) (T u)‖ ^ 2 := by
  obtain ⟨_, hM, t, T, hT, hsub⟩ := exists_offsetFamily hk hb
  refine ⟨T, hT, fun u => ?_⟩
  obtain ⟨hi, he, ht, hb', hg, hn, hf⟩ := hsub u
  have hvi := sector_labeling_injective hv
  obtain ⟨hd, hd₁, hd₂, hsep⟩ := root_distance_offsets hm hev v hr hv hk hM
    (t u) ht hb' hg hn hf
  have hw := prod_radialWeight_lower hk (show 0 < m by omega)
    (fun a => ‖v (t u a) - v 0‖) hd hd₁ hd₂
  have hratio := trinomial_derivative_ratio hm hev v hr hvi (0 : Fin m)
  refine le_trans ?_ (le_norm_sq_tupleExtension_const hvi hk (T u) hi (t u) he.symm
    (1/10) (by norm_num) (fun j _ => (hratio j).1) (1/(32*(k:ℝ))) ?_ hsep)
  · unfold offsetEntryConstant
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  · have : 0 < k := by omega
    positivity

/-- The contribution of all free choices to the squared norm of the row. -/
theorem tupleExtension_norm_sq_lower_large
    (hm : 2 ≤ m) (hev : Even m) (hk : 2 ≤ k) (hb : 8 * k ≤ m)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i) :
    (offsetEntryConstant k * (1 / (8 * (k : ℝ))) ^ freeOffsets k) *
      (m : ℝ) ^ k.choose 2 ≤ ‖tupleExtension k v‖ ^ 2 := by
  let _ : NeZero m := ⟨by omega⟩
  let L := m / (4 * k)
  let U := Fin (freeOffsets k) → Fin L
  let A := tupleExtension k v
  let I : Fin k → Fin m := fun _ => 0
  have hmL : (1 / (8 * (k : ℝ))) * m ≤ (L : ℝ) := by
    have hk' : 0 < k := by omega
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast (offsetFamily_scale hk hb).2
  obtain ⟨T, hT, h⟩ := tupleExtension_offset_entries hm hev hk hb v hr hv
  have hrow := pow_le_pow_left₀ (Real.sqrt_nonneg _) (row_norm_le_l2_opNorm A I) 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hrow
  have hc : Fintype.card U = L ^ freeOffsets k := by
    simp [U]
  calc
    _ = ((1 / (8 * (k : ℝ))) * m) ^ freeOffsets k *
        (offsetEntryConstant k * (m : ℝ) ^ (k.choose 2 - freeOffsets k)) := by
      rw [mul_pow, ← mul_assoc, mul_comm _ (offsetEntryConstant k), ← mul_assoc,
        mul_assoc (offsetEntryConstant k * _), ← pow_add, Nat.add_sub_of_le (freeOffsets_le hk)]
    _ ≤ (L : ℝ) ^ freeOffsets k *
        (offsetEntryConstant k * (m : ℝ) ^ (k.choose 2 - freeOffsets k)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmL _)
        (mul_nonneg (offsetEntryConstant_pos hk).le (by positivity))
    _ = ∑ _u : U, offsetEntryConstant k * (m : ℝ) ^ (k.choose 2 - freeOffsets k) := by
      rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ ∑ J, ‖A I J‖ ^ 2 :=
      Finset.sum_le_sum_of_injOn T hT.injOn (Finset.subset_univ _)
        (fun u _ => h u) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hrow

/-- A positive constant valid for both the offset family and smaller m. -/
def tupleExtensionLower (k : ℕ) : ℝ :=
  min (offsetEntryConstant k * (1 / (8 * (k : ℝ))) ^ freeOffsets k)
    ((1 / (8 * (k : ℝ))) ^ k.choose 2)

theorem tupleExtensionLower_pos (hk : 2 ≤ k) : 0 < tupleExtensionLower k := by
  have hk' : 0 < k := by omega
  have hh := offsetEntryConstant_pos hk
  unfold tupleExtensionLower
  positivity

/-- For small degrees, the increasing rows already contain the identity. -/
theorem tupleExtension_norm_sq_lower
    (hm : 2 ≤ m) (hev : Even m) (hk : 2 ≤ k) (h : k ≤ m)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i) :
    tupleExtensionLower k * (m : ℝ) ^ k.choose 2 ≤ ‖tupleExtension k v‖ ^ 2 := by
  by_cases hb : 8 * k ≤ m
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (tupleExtension_norm_sq_lower_large hm hev hk hb v hr hv)
  let T := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb h)
  have he := congrFun (congrFun (tupleExtension_increasing (k := k)
    (sector_labeling_injective hv)) T) T
  rw [submatrix_apply, id_eq, Matrix.one_apply_eq] at he
  have h1 := entry_norm_le_l2_opNorm (tupleExtension k v)
    (Set.powersetCard.ofFinEmbEquiv.symm T) T
  rw [he, norm_one] at h1
  have hk' : 0 < k := by omega
  have hle : 1 / (8 * (k : ℝ)) * m ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact_mod_cast (le_of_not_ge hb)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
  rw [← mul_pow]
  exact (pow_le_one₀ (by positivity) hle).trans (one_le_pow₀ h1)

end RSF
