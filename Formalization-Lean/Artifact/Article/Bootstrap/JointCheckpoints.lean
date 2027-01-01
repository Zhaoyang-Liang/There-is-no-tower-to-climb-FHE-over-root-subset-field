import Artifact.Article.Bootstrap.Precision
import Artifact.Support.NoiseAnalysis.SharedChain

/-! # Joint precision for all checkpoints after U30

State 0 contributes its bias, source matrix and residual, but the reported
checkpoints are 1 through r. The pair of row indices for a slot can change
from stage to stage, leaving room for intermediate or saved branches.
-/

noncomputable section
namespace RSF
open RSFBase.NoiseAnalysis RSFBase.NoiseAnalysis.SharedChain MeasureTheory Matrix

variable {Ω K T : Type*} [MeasurableSpace Ω] [Fintype K] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → K → ℝ} {S : Matrix K K ℝ} {G : Set Ω}
    {I : ℕ → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- One application of T4 to r × |D| complex outputs. The common failure
event is charged once. The exponential moment bound uses the original law. -/
theorem joint_checkpoint_precision {r : ℕ} (hr : 1 ≤ r) {D : Finset T} (hD : D.Nonempty)
    (slot : ∀ j, T → I j × I j)
    (A : ∀ i, Matrix (I (i+1)) (I i) ℝ)
    (m q : ∀ i, I i → ℝ) (B : ∀ i, Matrix (I i) K ℝ)
    (e ρ : Ω → ∀ j, I j → ℝ)
    (h₀ : ∀ ω ∈ G, e ω 0 = m 0 + B 0 *ᵥ X ω + ρ ω 0)
    (hstep : ∀ ω ∈ G, ∀ i < r, e ω (i+1) =
      A i *ᵥ e ω i + m (i+1) + B (i+1) *ᵥ X ω + ρ ω (i+1))
    (hq : ∀ ω ∈ G, ∀ i ≤ r, ∀ a, |ρ ω i a| ≤ q i a)
    (hS : S.PosSemidef)
    (hi : ∀ u : K → ℝ, Integrable (fun ω => Real.exp (u ⬝ᵥ X ω)) μ)
    (hb : ∀ u : K → ℝ, ∫ ω, Real.exp (u ⬝ᵥ X ω) ∂μ ≤ Real.exp (quad S u / 2))
    {δ δ₀ : ℝ} (hG : μ.real Gᶜ ≤ δ₀) (hδ : 0 < δ) (h₁ : δ < 1 - δ₀) :
    let C := Finset.Icc 1 r ×ˢ D
    let hC : C.Nonempty := (Finset.nonempty_Icc.mpr hr).product hD
    let bound := C.sup' hC fun (j,t) =>
      ‖pairValue (slot j t) (bias A m j)‖ + pairBound (slot j t) (envelope A q j) +
        radius (r * D.card) δ (rowQuadratic (pairRow (slot j t) (rows A B j)) S)
    μ.real {ω | bound < C.sup' hC (fun (j,t) => ‖pairValue (slot j t) (e ω j)‖)} ≤ δ₀ + δ := by
  intro C hC
  have hc : C.card = r * D.card := by simp [C, Finset.card_product, Nat.card_Icc]
  rw [← hc]
  refine precision_target (D := C) (X := X) (S := S) (G := G)
    (e := fun p ω => pairValue (slot p.1 p.2) (e ω p.1))
    (b := fun p => pairValue (slot p.1 p.2) (bias A m p.1))
    (a := fun p => pairRow (slot p.1 p.2) (rows A B p.1))
    (d := fun p => pairBound (slot p.1 p.2) (envelope A q p.1))
    hC hS hi hb ?_ hG hδ h₁
  rintro ⟨j,t⟩ hj ω hω
  have hjr : j ≤ r := (Finset.mem_Icc.mp (Finset.mem_product.mp hj).1).2
  exact pair_remainder (slot j t) _ _ _ _ _
    (SharedChain.remainder A m B (X ω) (e ω) (ρ ω) q j (h₀ ω hω)
      (fun i h => hstep ω hω i (lt_of_lt_of_le h hjr))
      (fun i h => hq ω hω i (h.trans hjr)))

end RSF
