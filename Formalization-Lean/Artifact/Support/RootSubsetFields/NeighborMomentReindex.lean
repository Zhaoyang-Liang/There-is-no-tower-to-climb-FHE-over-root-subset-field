import Artifact.Support.RootSubsetFields.NeighborMoments
import Mathlib.Order.Hom.PowersetCard

/-! # Single replacements under an enumeration of the roots -/

noncomputable section
namespace RootSubsetFields
open Set Polynomial

variable {m k : ℕ} {I E L : Type*} [DecidableEq I]
    [Field E] [CharZero E] [Field L] [CharZero L]
    {α : I → E} {T : Finset I} {j : E →ₐ[ℚ] L}
    {e : powersetCard I T.card → (subsetField ℚ α T →ₐ[ℚ] L)}

section
omit [DecidableEq I]

/-- The embeddings selected by an ordered enumeration agree with the
embeddings characterized by the coefficients of each factor. -/
theorem ordered_eval_eq (t : Fin T.card ↪ I) (ht : Finset.univ.map t = T)
    (g : Fin m ≃ I) (he : ∀ U n, e U (coeffIn ℚ α T n) = j ((subsetPoly α U.val).coeff n))
    (U : powersetCard (Fin m) T.card)
    (d : subsetField ℚ α T →ₐ[ℚ] L) (f : E →ₐ[ℚ] L) (hf : ∀ y, d y = f y.val)
    (hroot : ∀ i, f (α (t i)) = j (α (g (powersetCard.ofFinEmbEquiv.symm U i)))) :
    d = e (powersetCard.map T.card g.toEmbedding U) := by
  have hu : Finset.univ.map (powersetCard.ofFinEmbEquiv.symm U).toEmbedding = U.val :=
    congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply U)
  have hm : (subsetPoly α T).map f.toRingHom =
      (subsetPoly α (U.val.map g.toEmbedding)).map j.toRingHom := by
    unfold subsetPoly
    conv_lhs => rw [← ht]
    conv_rhs => rw [← hu]
    simp only [Finset.prod_map, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    exact Finset.prod_congr rfl fun i _ => congrArg (fun z : L => X - C z) (hroot i)
  apply IntermediateField.adjoin_algHom_ext ℚ
  rintro _ ⟨n, rfl⟩
  change d (coeffIn ℚ α T n) = e _ (coeffIn ℚ α T n)
  rw [hf, he]
  have hc := congrArg (fun p : L[X] => p.coeff n) hm
  simp only [Polynomial.coeff_map] at hc
  exact hc

end

/-- Relabeling the roots carries the same coefficient maps to a rectangular
grid with dimensions k and m−k, independently of the ordering of the rows. -/
theorem NeighborMomentFormula.reindex
    {F : NeighborExponents T → (coefficientRing α T →+ coefficientRing α T)}
    (hF : NeighborMomentFormula α T j e F)
    (he : ∀ U n, e U (coeffIn ℚ α T n) = j ((subsetPoly α U.val).coeff n))
    (t : Fin k ↪ I) (ht : Finset.univ.map t = T)
    (g : Fin m ≃ I) (d : powersetCard (Fin m) k → (subsetField ℚ α T →ₐ[ℚ] L))
    (hd : ∀ U, ∃ f : E →ₐ[ℚ] L, (∀ y, d U y = f y.val) ∧
      ∀ i, f (α (t i)) = j (α (g (powersetCard.ofFinEmbEquiv.symm U i)))) :
    ∃ G : Fin k × Fin (m - k) → (coefficientRing α T →+ coefficientRing α T),
      ∀ (x : coefficientRing α T) (U V : powersetCard (Fin m) k) (i l : Fin m),
        i ∈ U.val → l ∉ U.val → V.val = insert l (U.val.erase i) →
        d V x.val = ∑ b, j (α (g i)) ^ b.1.val * j (α (g l)) ^ b.2.val * d U (G b x).val := by
  have hk : T.card = k := by
    rw [← ht, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  subst k
  let u := powersetCard.map T.card g.toEmbedding
  have heq (U : powersetCard (Fin m) T.card) : d U = e (u U) := by
    obtain ⟨f, hf, hroot⟩ := hd U
    exact ordered_eval_eq t ht g he U (d U) f hf hroot
  have hm : m = Nat.card I := by rw [← Nat.card_congr g, Nat.card_fin]
  let σ : Fin T.card × Fin (m - T.card) ≃ NeighborExponents T :=
    Equiv.prodCongr (Equiv.refl _) (finCongr (congrArg (· - T.card) hm))
  refine ⟨fun b => F (σ b), ?_⟩
  intro x U V i l hi hl hV
  have hi' : g i ∈ (u U).val := Finset.mem_map.mpr ⟨i, hi, rfl⟩
  have hl' : g l ∉ (u U).val := fun h => hl ((Finset.mem_map' g.toEmbedding).mp h)
  have hV' : (u V).val = insert (g l) ((u U).val.erase (g i)) := by
    change V.val.map g.toEmbedding = insert (g l) ((U.val.map g.toEmbedding).erase (g i))
    rw [hV, Finset.map_insert, Finset.map_erase]
    rfl
  simp only [heq]
  rw [hF x (u U) (u V) (g i) (g l) hi' hl' hV', ← σ.sum_comp]
  rfl

end RootSubsetFields
