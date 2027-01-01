import Artifact.Support.LinearAlgebra.AxisLayer
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Data.Fin.SuccPred

/-! # Increasing labels of the two subsets of an axis layer -/

noncomputable section
namespace RSFBase
open Set

variable {m n : ℕ}

/-- The increasing enumeration of the subset. -/
abbrev axisLabel (S : powersetCard (Fin m) n) : Fin n ↪o Fin m :=
  powersetCard.ofFinEmbEquiv.symm S

/-- The location of a marked element in the increasing enumeration. -/
def axisMark (S : powersetCard (Fin m) n) (i : ↥S.val) : Fin n :=
  ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S i.val).mpr i.property).choose

@[simp] theorem axisLabel_axisMark (S : powersetCard (Fin m) n) (i : ↥S.val) :
    axisLabel S (axisMark S i) = i.val :=
  ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S i.val).mpr i.property).choose_spec

theorem axisRank_axisLabel (S : powersetCard (Fin m) n) (t : Fin n) :
    axisRank (axisLabel S t) S.val = t.val := by
  have hr : Finset.univ.map (axisLabel S).toEmbedding = S.val :=
    congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply S)
  have he : S.val.filter (· < axisLabel S t) = (Finset.Iio t).map (axisLabel S).toEmbedding := by
    rw [← hr, Finset.filter_map]
    congr 1
    ext s
    simp
  rw [axisRank, he, Finset.card_map, Fin.card_Iio]

theorem axisRank_eq_axisMark (S : powersetCard (Fin m) n) (i : ↥S.val) :
    axisRank i.val S.val = (axisMark S i).val := by
  simpa only [axisLabel_axisMark] using axisRank_axisLabel S (axisMark S i)

theorem axisLabel_erase (S : powersetCard (Fin m) (n + 1)) (i : ↥S.val) (t : Fin n) :
    axisLabel (axisErase S i) t = axisLabel S ((axisMark S i).succAbove t) := by
  let r := axisMark S i
  have mem (u : Fin n) : (axisLabel S ∘ r.succAbove) u ∈ (axisErase S i).val := by
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · exact fun h => Fin.succAbove_ne r u
        ((axisLabel S).injective (h.trans (axisLabel_axisMark S i).symm))
    · exact (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨r.succAbove u, rfl⟩
  exact (congrFun (Finset.orderEmbOfFin_unique (axisErase S i).property mem
    ((axisLabel S).strictMono.comp r.succAboveOrderEmb.strictMono)) t).symm

/-- Mark the newly inserted element. -/
def axisInserted (S : powersetCard (Fin m) n) (j : ↥S.valᶜ) : ↥(axisInsert S j).val :=
  ⟨j.val, Finset.mem_insert_self _ _⟩

theorem axisLabel_insert (S : powersetCard (Fin m) n) (j : ↥S.valᶜ) (t : Fin n) :
    axisLabel S t =
      axisLabel (axisInsert S j) ((axisMark _ (axisInserted S j)).succAbove t) := by
  have he : axisErase (axisInsert S j) (axisInserted S j) = S :=
    Subtype.ext (Finset.erase_insert (Finset.mem_compl.mp j.property))
  have h := axisLabel_erase _ (axisInserted S j) t
  rw [he] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem axisMark_insert_val (S : powersetCard (Fin m) n) (j : ↥S.valᶜ) :
    (axisMark _ (axisInserted S j)).val = axisRank j.val S.val := by
  rw [← axisRank_eq_axisMark]
  simp only [axisRank, axisInserted, axisInsert_val]
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_insert]
  by_cases hx : x = j.val <;> simp [hx]

end RSFBase
