import Artifact.Article.Transforms.PackingRecovery
import Artifact.Article.Transforms.NewtonTriples

/-! # Three forward and three inverse real block layers for triples -/

noncomputable section
namespace RSF
open RSFBase Matrix Set
open scoped ComplexConjugate

variable {ι : Type*} {m : ℕ}

/-- The pair of real coefficient vectors representing a complex vector. -/
def coefficientParts (x : ι → ℂ) : (ι → ℝ) × (ι → ℝ) :=
  (fun i => (x i).re, fun i => (x i).im)

/-- One real block layer. The first row uses a minus sign and the second a plus sign. -/
def realBlockApply [Fintype ι] (A : Matrix ι ι ℂ) (x : (ι → ℝ) × (ι → ℝ)) :
    (ι → ℝ) × (ι → ℝ) :=
  (A.map Complex.re *ᵥ x.1 - A.map Complex.im *ᵥ x.2,
   A.map Complex.im *ᵥ x.1 + A.map Complex.re *ᵥ x.2)

theorem realBlockApply_parts [Fintype ι] (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    realBlockApply A (coefficientParts x) = coefficientParts (A *ᵥ x) := by
  ext i
  · simp only [realBlockApply, coefficientParts, Pi.sub_apply, mulVec, dotProduct,
      Matrix.map_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
  · simp only [realBlockApply, coefficientParts, Pi.add_apply, mulVec, dotProduct,
      Matrix.map_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib, add_comm]

/-- A full Newton recurrence in real coordinates. Both later layers reuse the input. -/
def tripleBlockLayers (A : Matrix (Fin m) (Fin m) ℂ)
    (x : (powersetCard (Fin m) 3 → ℝ) × (powersetCard (Fin m) 3 → ℝ)) :
    (powersetCard (Fin m) 3 → ℝ) × (powersetCard (Fin m) 3 → ℝ) :=
  let P := fun j : ℕ => additiveCompound 3 (A ^ j)
  let z₁ := realBlockApply (P 1) x
  let z₂ := realBlockApply (P 1) z₁ - (3 : ℝ) • realBlockApply (P 2) x
  (6 : ℝ)⁻¹ • (realBlockApply (P 1) z₂ + (2 : ℝ) • realBlockApply (P 3) x)

/-- The real-only final row uses no imaginary output of the third layer. -/
theorem tripleBlockLayers_fst (A : Matrix (Fin m) (Fin m) ℂ)
    (x : (powersetCard (Fin m) 3 → ℝ) × (powersetCard (Fin m) 3 → ℝ)) :
    let P := fun j : ℕ => additiveCompound 3 (A ^ j)
    let z₁ := realBlockApply (P 1) x
    let z₂ := realBlockApply (P 1) z₁ - (3 : ℝ) • realBlockApply (P 2) x
    (tripleBlockLayers A x).1 = (6 : ℝ)⁻¹ •
      (((P 1).map Complex.re *ᵥ z₂.1 - (P 1).map Complex.im *ᵥ z₂.2) + (2 : ℝ) •
        ((P 3).map Complex.re *ᵥ x.1 - (P 3).map Complex.im *ᵥ x.2)) := rfl

private theorem parts_smul (r : ℝ) (x : ι → ℂ) :
    coefficientParts ((r : ℂ) • x) = r • coefficientParts x := by
  ext i <;> simp [coefficientParts]

private theorem parts_sub (x y : ι → ℂ) :
    coefficientParts (x - y) = coefficientParts x - coefficientParts y := by
  ext i <;> simp [coefficientParts]

private theorem parts_add (x y : ι → ℂ) :
    coefficientParts (x + y) = coefficientParts x + coefficientParts y := by
  ext i <;> simp [coefficientParts]

theorem tripleBlockLayers_parts (A : Matrix (Fin m) (Fin m) ℂ)
    (x : powersetCard (Fin m) 3 → ℂ) :
    tripleBlockLayers A (coefficientParts x) = coefficientParts (compound 3 A *ᵥ x) := by
  have h₃ := parts_smul (ι := powersetCard (Fin m) 3) 3
  have h₂ := parts_smul (ι := powersetCard (Fin m) 3) 2
  have h₆ := parts_smul (ι := powersetCard (Fin m) 3) (6 : ℝ)⁻¹
  simp only [Complex.ofReal_inv, Complex.ofReal_ofNat] at h₃ h₂ h₆
  rw [← newton_triples_layers A x]
  simp only [tripleBlockLayers, realBlockApply_parts, ← h₃, ← h₂, ← h₆, ← parts_sub, ← parts_add]

/-- The second forward layer in the paper, including the saved real input. -/
theorem tripleBlockLayers_second_real (A : Matrix (Fin m) (Fin m) ℂ)
    (x : powersetCard (Fin m) 3 → ℝ) :
    let P := fun j : ℕ => additiveCompound 3 (A ^ j)
    let z₁ := realBlockApply (P 1) (x, 0)
    let z₂ := realBlockApply (P 1) z₁ - (3 : ℝ) • realBlockApply (P 2) (x, 0)
    z₂ = ((P 1).map Complex.re *ᵥ z₁.1 - (P 1).map Complex.im *ᵥ z₁.2 -
           (3 : ℝ) • ((P 2).map Complex.re *ᵥ x),
          (P 1).map Complex.im *ᵥ z₁.1 + (P 1).map Complex.re *ᵥ z₁.2 -
           (3 : ℝ) • ((P 2).map Complex.im *ᵥ x)) := by
  simp [realBlockApply]

/-- All six real block layers, with the two signed exact exponentials between
the transforms. The return value is just the first row of the last layer. -/
theorem six_layer_packing_recovery (hm : 3 ≤ m) (hev : Even m) {α : Fin m → ℂ}
    (hα : Function.Injective α) (hc : ∀ i, conj (α i) = α i.rev) {J : ℝ} (hJ : 0 ≤ J)
    (x : powersetCard (Fin m) 3 → ℝ) (h : powersetCard (Fin m) 3 → ℤ) :
    let V := (Real.sqrt m : ℂ)⁻¹ • vandermonde α
    let S := schurMatrix hm α
    let δ := schurDelta 3 (Real.sqrt m)⁻¹ α
    let w := slotPackingSign m 3
    let z := tripleBlockLayers V⁻¹ ((fun i => x i + h i), 0)
    let p := S *ᵥ (fun i => (z.1 i : ℂ))
    let q := S *ᵥ (fun i => (z.2 i : ℂ))
    let a := signedExp (J + 2) (signedFirst (J + 2) w δ p q)
    let b := signedExp (J + 2) (signedSecond (J + 2) w δ p q)
    let b₀ := S⁻¹ *ᵥ recoveryZero δ a b
    let b₁ := S⁻¹ *ᵥ recoveryOne w δ a b
    (tripleBlockLayers V (fun i => (b₀ i).re, fun i => (b₁ i).re)).1 = scaledSin ∘ x := by
  let V := (Real.sqrt m : ℂ)⁻¹ • vandermonde α
  let u := fun i => ((x i + h i : ℝ) : ℂ)
  have hu : ((fun i => x i + h i), (0 : powersetCard (Fin m) 3 → ℝ)) = coefficientParts u := by
    ext i <;> simp only [coefficientParts, u, Complex.ofReal_re, Complex.ofReal_im, Pi.zero_apply]
  dsimp only
  rw [hu, tripleBlockLayers_parts]
  let b := tripleRecoveryCoefficients hm α J x h
  obtain ⟨h₀, h₁, hout⟩ := packing_and_recovery hm hev hα hc hJ x h
  change (tripleBlockLayers V (fun i => (b.1 i).re, fun i => (b.2 i).re)).1 = _
  have hb : ((fun i => (b.1 i).re), (fun i => (b.2 i).re)) =
      coefficientParts (b.1 + Complex.I • b.2) := by
    change ∀ i, (b.1 i).im = 0 at h₀
    change ∀ i, (b.2 i).im = 0 at h₁
    ext i <;> simp only [coefficientParts, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.add_im, Complex.I_mul_re, Complex.I_mul_im, h₀, h₁,
      neg_zero, zero_add, add_zero]
  rw [hb, tripleBlockLayers_parts]
  exact funext fun i => (hout i).1

end RSF
