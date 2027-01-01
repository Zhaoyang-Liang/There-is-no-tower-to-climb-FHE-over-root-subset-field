import Artifact.Article.Certificates.RowRatio
import Artifact.Article.Fields.RootSeparation

/-! # Consecutive subsets and the ratio of Schur and monomial row norms -/

namespace RSF
open Set
open scoped Real

variable {m k : ℕ}

/-- A block of k consecutive indices in the increasing angular numbering. -/
def consecutive (T : powersetCard (Fin m) k) : Prop :=
  ∃ a : ℕ, ∀ i ∈ T.val, a ≤ i.val ∧ i.val < a + k

theorem exists_consecutive (h : k ≤ m) : ∃ T : powersetCard (Fin m) k, consecutive T := by
  let f : Fin k ↪o Fin m := Fin.castLEOrderEmb h
  refine ⟨powersetCard.ofFinEmbEquiv f, 0, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := (powersetCard.mem_ofFinEmbEquiv_iff_mem_range f i).mp hi
  simp [f]

/-- The numbering required in the diameter estimate exists for every even degree. -/
theorem exists_sector_labeling (hm : 2 ≤ m) (hev : Even m) :
    ∃ v : Fin m → ℂ, (∀ i, v i ^ m - v i + 2 = 0) ∧
      ∀ i, sectorCenter m (v i) = indexedCenter i := by
  obtain ⟨f, hf⟩ := labeling_of_unique hm hev (sector_unique hm hev)
  exact ⟨fun i => (f i).val, fun i => complexRoot_equation (f i), hf⟩

theorem sector_labeling_injective {v : Fin m → ℂ}
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i) : Function.Injective v := by
  intro i j h
  apply indexedCenter_injective
  rw [← hv i, ← hv j, h]

theorem consecutive_diameter (hm : 2 ≤ m) (hev : Even m) {v : Fin m → ℂ}
    (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i)
    {T : powersetCard (Fin m) k} (hT : consecutive T) (i j : Fin k) :
    ‖selectedValues v T i - selectedValues v T j‖ ≤ (2 + 4 * π * k) / m := by
  obtain ⟨a, ha⟩ := hT
  let f := powersetCard.ofFinEmbEquiv.symm T
  have h (l : Fin k) : a ≤ (f l).val ∧ (f l).val < a + k :=
    ha _ ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T (f l)).mp ⟨l, rfl⟩)
  have hi := h i
  have hj := h j
  exact root_local_diameter hm hev (hr (f i)) (hr (f j)) (hv _) (hv _)
    (hi.2.trans_le (Nat.add_le_add_right hj.1 _)) (hj.2.trans_le (Nat.add_le_add_right hi.1 _))

/-- Explicit k-dependent constants in the ratio estimate, with the maximum taken
over all k-subsets. The two separate row estimates hold for arbitrary root labels. -/
theorem consecutive_row_ratio (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    {v : Fin m → ℂ} (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i)
    {T : powersetCard (Fin m) k} (hT : consecutive T) :
    let R := Finset.univ.sup' ⟨T, Finset.mem_univ _⟩ (rowRatio h v)
    (((10 : ℝ) ^ k)⁻¹ / (k.factorial * (4 : ℝ) ^ k) / (2 + 4 * π * k) ^ k.choose 2) *
        (m : ℝ) ^ k.choose 2 ≤ rowRatio h v T ∧
      rowRatio h v T ≤ R ∧
      R ≤ ((4 ^ k * Real.sqrt ((k : ℝ) ^ k)) * Real.sqrt k.factorial / 2 ^ k.choose 2) *
        (m : ℝ) ^ k.choose 2 := by
  have hinj := sector_labeling_injective hv
  exact rowRatio_max_bounds_of_spacing_diameter hm hev h hr hinj (a := 2) (by norm_num)
    (fun i j hij => root_separation hm (hr _) (hr _) (hinj.ne hij)) T
    (D := 2 + 4 * π * k) (by positivity)
    (fun i j _ => consecutive_diameter hm hev hr hv hT i j)

end RSF
