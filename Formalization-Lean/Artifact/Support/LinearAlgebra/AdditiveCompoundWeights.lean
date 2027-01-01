import Artifact.Support.LinearAlgebra.AdditiveCompoundSupport

/-! # Weighted additive compounds and recovery from single-replacement data -/

noncomputable section
namespace RSFBase
open Set Matrix

variable {I F B : Type*} [Fintype I] [LinearOrder I] [Field F] [Fintype B] {k : ℕ}

/-- Coordinate scaling by the ratio of the input and output weights. -/
def scaledAdditiveCompound (δ : powersetCard I k → F) (A : Matrix I I F) :=
  diagonal (fun T => (δ T)⁻¹) * additiveCompound k A * diagonal δ

theorem scaledAdditiveCompound_entry (δ : powersetCard I k → F) (A : Matrix I I F)
    (s t : powersetCard I k) :
    scaledAdditiveCompound δ A s t = additiveCompound k A s t * δ t / δ s := by
  rw [scaledAdditiveCompound, mul_diagonal, diagonal_mul, div_eq_mul_inv]
  ac_rfl

theorem scaledAdditiveCompound_diag (δ : powersetCard I k → F) (A : Matrix I I F)
    (s : powersetCard I k) (hs : δ s ≠ 0) :
    scaledAdditiveCompound δ A s s = ∑ i ∈ s.val, A i i := by
  rw [scaledAdditiveCompound_entry, additiveCompound_diag, mul_div_cancel_right₀ _ hs]

theorem scaledAdditiveCompound_neighbor (δ : powersetCard I k → F) (A : Matrix I I F)
    (s t : powersetCard I k) {i j : I} (hi : i ∈ s.val) (hj : j ∉ s.val)
    (ht : t.val = insert j (s.val.erase i)) :
    scaledAdditiveCompound δ A s t =
      (-1 : F) ^ ((s.val.filter (· < i)).card + (t.val.filter (· < j)).card) *
        A i j * δ t / δ s := by
  rw [scaledAdditiveCompound_entry, additiveCompound_neighbor A s t hi hj ht]

theorem scaledAdditiveCompound_support (δ : powersetCard I k → F) (A : Matrix I I F)
    (s t : powersetCard I k) (hne : scaledAdditiveCompound δ A s t ≠ 0) :
    s = t ∨ ∃ i ∈ s.val, ∃ j ∉ s.val, t.val = insert j (s.val.erase i) := by
  apply additiveCompound_support A s t
  intro h
  exact hne (by simp [scaledAdditiveCompound_entry, h])

variable (δ : powersetCard I k → F) (M Z : Matrix I I F)
  (hM : ∀ i, M i i = 0) (hZ : ∀ i j, i ≠ j → Z i j = 0)
  (u v : B → I → F) (w : B → powersetCard I k → F) (s : powersetCard I k → F)
  (hs : ∀ (T U : powersetCard I k) (i j : I), i ∈ T.val → j ∉ T.val →
    U.val = insert j (T.val.erase i) → s U = ∑ b, u b i * v b j * w b T)

include hM hZ hs

/-- For each directed edge the weight expansion uses the values at the output only. -/
theorem scaledAdditiveCompound_recover_entry (T U : powersetCard I k) :
    scaledAdditiveCompound δ (M + Z) T U * s U =
      scaledAdditiveCompound δ Z T U * s T +
        ∑ b, scaledAdditiveCompound δ (diagonal (u b) * M * diagonal (v b)) T U * w b T := by
  by_cases h : T = U
  · subst U
    simp [scaledAdditiveCompound_entry, additiveCompound_diag, hM]
  by_cases hadj : ∃ i ∈ T.val, ∃ j ∉ T.val, U.val = insert j (T.val.erase i)
  · obtain ⟨i, hi, j, hj, hU⟩ := hadj
    have hij : i ≠ j := fun he => hj (he ▸ hi)
    simp only [scaledAdditiveCompound_neighbor δ _ T U hi hj hU,
      Matrix.add_apply, hZ i j hij, add_zero, mul_zero, zero_div, zero_mul, zero_add,
      mul_diagonal, diagonal_mul]
    rw [hs T U i j hi hj hU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [div_eq_mul_inv]
    ac_rfl
  · have he (A : Matrix I I F) : scaledAdditiveCompound δ A T U = 0 := by
      by_contra hne
      exact hadj ((scaledAdditiveCompound_support δ A T U hne).resolve_left h)
    simp [he]

/-- Apply the same expansion to a pair of input vectors. -/
theorem scaledAdditiveCompound_recover (x y : powersetCard I k → F) :
    (scaledAdditiveCompound δ (M + Z)) *ᵥ (x + y * s) =
      (scaledAdditiveCompound δ (M + Z)) *ᵥ x +
      ((scaledAdditiveCompound δ Z) *ᵥ y) * s +
      ∑ b, ((scaledAdditiveCompound δ (diagonal (u b) * M * diagonal (v b))) *ᵥ y) * w b := by
  rw [Matrix.mulVec_add, add_assoc]
  congr 1
  ext T
  simp only [Matrix.mulVec, dotProduct, Pi.mul_apply, Pi.add_apply, Finset.sum_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  have he := congrArg (fun a => a * y U)
    (scaledAdditiveCompound_recover_entry δ M Z hM hZ u v w s hs T U)
  simp only [add_mul, Finset.sum_mul] at he
  simpa only [mul_assoc, mul_left_comm, mul_comm] using he

omit hs in
/-- Transfer coordinate recovery to any ring with jointly faithful evaluation maps. -/
theorem scaledAdditiveCompound_recover_ring {R : Type*} [CommRing R]
    (e : powersetCard I k → R →+* F) (he : Function.Injective (fun z => fun T => e T z))
    (D D₁ : R → R) (H : B → R → R) (f : B → R) (r : R)
    (hr : ∀ (T U : powersetCard I k) (i j : I), i ∈ T.val → j ∉ T.val →
      U.val = insert j (T.val.erase i) → e U r = ∑ b, u b i * v b j * e T (f b))
    (hD : ∀ z T, e T (D z) = ((scaledAdditiveCompound δ (M + Z)) *ᵥ fun U => e U z) T)
    (hD₁ : ∀ z T, e T (D₁ z) = ((scaledAdditiveCompound δ Z) *ᵥ fun U => e U z) T)
    (hH : ∀ b z T, e T (H b z) =
      ((scaledAdditiveCompound δ (diagonal (u b) * M * diagonal (v b))) *ᵥ fun U => e U z) T)
    (x y : R) : D (x + y * r) = D x + D₁ y * r + ∑ b, H b y * f b := by
  apply he
  funext T
  have h := congrFun (scaledAdditiveCompound_recover δ M Z hM hZ u v
    (fun b T => e T (f b)) (fun U => e U r) hr (fun U => e U x) (fun U => e U y)) T
  simp only [map_add, map_mul, map_sum, hD, hD₁, hH, Pi.add_apply, Pi.mul_apply,
    Finset.sum_apply] at h ⊢
  exact h

end RSFBase
