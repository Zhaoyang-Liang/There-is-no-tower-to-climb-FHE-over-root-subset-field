import Artifact.Support.NumberTheory.ActiveEmbeddings
import Artifact.Article.Orders.OrderUnits
import Artifact.Article.Encoding.SlotCover

/-! # Tolerances and exact mask minimizers for the trinomial coefficient order -/

namespace RSF
open NumberField RSFBase RootSubsetFields
open scoped Classical

variable {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card)

include hm hev hk

/-- The weighted geometric mean counts real places once and complex places twice. -/
theorem trinomial_slot_tolerances :
    let K := rootField (trinomial m) T
    let _ : NumberField K := NumberField.mk
    let A := coefficientRing (root (trinomial m)) T
    let N := m.choose T.card
    ∃ C : ℝ, 1 / 2 ≤ C ∧ ∀ Δ : ℝ, 0 < Δ → ∀ ε : InfinitePlace K → ℝ,
      (∀ w, 0 < ε w) →
      let t := Δ * ∏ w, ε w ^ ((w.mult : ℝ) / N)
      (DecodedCover A Δ ε → 1 / 2 ≤ t) ∧ (C ≤ t → DecodedCover A Δ ε) := by
  intro K inst A N
  have hN : Fintype.card (K →+* ℂ) = N :=
    (Embeddings.card K ℂ).trans (embeddings hm hev T IsAlgClosed.lift).2.1
  obtain ⟨B, hB, hc⟩ := coefficientRing_slot_cover hm hev T hk
  have H := (coefficientRing_isOrder_trinomial hm T).slot_tolerances hB hc
  rw [← hN]
  exact H

/-- For the selected places D, let q be the total inactive weight.
Both constants are independent of the scale. The witness realizes
the minimum, including when Δ is too small for nearest rounding to suffice. -/
theorem trinomial_mask_minimum :
    let K := rootField (trinomial m) T
    let _ : NumberField K := NumberField.mk
    let A := coefficientRing (root (trinomial m)) T
    let N := m.choose T.card
    ∀ D : Finset (InfinitePlace K), ∀ ε : ℝ, 0 < ε → ε < 1 →
      let q := ∑ w ∈ Dᶜ, w.mult
      0 < q → q < N →
        ∃ hi : (activeEmbeddings D)ᶜ.Nonempty, ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
          ∀ Δ : ℝ, 0 < Δ → ∃ μ : A, MaskFeasible (activeEmbeddings D) Δ ε μ ∧
            (∀ a : A, MaskFeasible (activeEmbeddings D) Δ ε a →
              inactivePeak (activeEmbeddings D) hi Δ μ ≤ inactivePeak (activeEmbeddings D) hi Δ a) ∧
            c * Δ ^ (-(N : ℝ) / q) ≤ inactivePeak (activeEmbeddings D) hi Δ μ ∧
            inactivePeak (activeEmbeddings D) hi Δ μ ≤ C * Δ ^ (-(N : ℝ) / q) := by
  intro K inst A N D ε hε he q hq hqN
  have hN : Fintype.card (K →+* ℂ) = N :=
    (Embeddings.card K ℂ).trans (embeddings hm hev T IsAlgClosed.lift).2.1
  have hw : (activeEmbeddings D)ᶜ.card = q := inactiveEmbeddings_card D
  have hi := Finset.card_pos.mp (hq.trans_eq hw.symm)
  have hd : (activeEmbeddings D).Nonempty := by
    have hs := Finset.card_add_card_compl (activeEmbeddings D)
    rw [hw, hN] at hs
    exact Finset.card_pos.mp (by omega)
  obtain ⟨B, hB, hc⟩ := coefficientRing_slot_cover hm hev T hk
  have H := (coefficientRing_isOrder_trinomial hm T).mask_minimum
    (coefficientRing_finite_of_slot_bound hm T) hB hc (activeEmbeddings_conj D) hd hi hε he
  refine ⟨hi, ?_⟩
  rw [← hN, ← hw]
  exact H

end RSF
