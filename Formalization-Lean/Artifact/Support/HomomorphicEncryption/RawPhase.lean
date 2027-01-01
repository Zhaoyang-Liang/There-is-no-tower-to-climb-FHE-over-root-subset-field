import Mathlib.Analysis.Complex.Basic
import Artifact.Support.HomomorphicEncryption.FreshPhase
import Artifact.Support.HomomorphicEncryption.ProductPhase

/-! # Normalized phase lifts for addition, reduction and raw products

A lift specifies an integral representative separately from its class and its
evaluation at one slot. Decoding that representative additionally requires
centering. All bounds below are pointwise.
-/

noncomputable section
namespace RSFBase.HomomorphicEncryption

open Module

variable {R κ ι : Type*} [CommRing R]

/-- The class of the integral lift `y` and its value at a positive scale.
The phase `z` can come from either a pair or a triple. -/
structure NormalizedLift (f : R →+* ℂ) (L : ℕ) (Δ : ℝ) (z y : R) (x ε : ℂ) : Prop where
  pos : 0 < Δ
  congr : (L : R) ∣ z - y
  eval : f y / (Δ : ℂ) = x + ε

/-- Linear and bilinear terms remaining after subtracting the target product. -/
def rawProductError (x x' ε ε' : ℂ) : ℂ := x * ε' + x' * ε + ε * ε'

/-- Componentwise multiplication by the encoded plaintext. -/
def multiplyPlain (red : Reduction R) (L : ℕ) (c : R × R) (μ : R) : R × R :=
  reducePair red L (c.1 * μ, c.2 * μ)

variable {f : R →+* ℂ} {L n : ℕ} {Δ Δ' : ℝ} {s y y' z z' : R}
  {c c' : R × R} {x x' ε ε' : ℂ}

theorem NormalizedLift.center [Finite κ] (b : Basis κ ℤ R)
    (h : NormalizedLift f L Δ z y x ε) (hc : basisCenter b L y = y) :
    basisCenter b L z = y :=
  (basisCenter_eq_of_dvd b h.congr).trans hc

theorem NormalizedLift.decode [Finite κ] (b : Basis κ ℤ R)
    (h : NormalizedLift f L Δ (phase s c) y x ε) (hc : basisCenter b L y = y) :
    f (decrypt b L s c) / (Δ : ℂ) = x + ε := by
  rw [decrypt, h.center b hc, h.eval]

/-- Equal scales allow the two signed errors to be added directly. -/
theorem NormalizedLift.add (red : Reduction R)
    (h : NormalizedLift f L Δ (phase s c) y x ε)
    (h' : NormalizedLift f L Δ (phase s c') y' x' ε') :
    NormalizedLift f L Δ (phase s (reducePair red L (c + c'))) (y + y')
      (x + x') (ε + ε') := by
  refine ⟨h.pos, ?_, ?_⟩
  · rw [← sub_add_sub_cancel _ (phase s (c + c'))]
    refine dvd_add (phase_reducePair red L s _) ?_
    rw [phase_add, add_sub_add_comm]
    exact dvd_add h.congr h'.congr
  · rw [map_add, add_div, h.eval, h'.eval, add_add_add_comm]

/-- Reducing to a divisor preserves the very same lift and scale. -/
theorem NormalizedLift.reduce (red : Reduction R) (hn : n ∣ L)
    (h : NormalizedLift f L Δ (phase s c) y x ε) :
    NormalizedLift f n Δ (phase s (reducePair red n c)) y x ε := by
  refine ⟨h.pos, ?_, h.eval⟩
  rw [← sub_add_sub_cancel _ (phase s c)]
  exact dvd_add (phase_reducePair red n s c) (dvd_trans hn.natCast h.congr)

/-- Centering at the smaller odd modulus suffices for *both* decryptions. -/
theorem NormalizedLift.decrypt_reduce [Finite κ] (b : Basis κ ℤ R)
    (red : Reduction R) (hL : Odd L) (hn : n ∣ L)
    (h : NormalizedLift f L Δ (phase s c) y x ε) (hc : basisCenter b n y = y) :
    decrypt b n s (reducePair red n c) = y ∧ decrypt b L s c = y ∧
    f (decrypt b n s (reducePair red n c)) / (Δ : ℂ) =
      f (decrypt b L s c) / (Δ : ℂ) := by
  have hc' : BasisCentered b n y := hc ▸ basisCenter_bound b (hL.of_dvd_nat hn) y
  have he : basisCenter b L y = y :=
    basisCenter_eq_self b hL fun i => (hc' i).mono (Nat.le_of_dvd hL.pos hn)
  have h₁ : decrypt b n s (reducePair red n c) = y := (h.reduce red hn).center b hc
  have h₂ : decrypt b L s c = y := h.center b he
  exact ⟨h₁, h₂, by rw [h₁, h₂]⟩

/-- Multiplication of arbitrary lifted phases, including products with a scalar. -/
theorem NormalizedLift.mul (h : NormalizedLift f L Δ z y x ε)
    (h' : NormalizedLift f L Δ' z' y' x' ε') :
    NormalizedLift f L (Δ * Δ') (z * z') (y * y') (x * x')
      (rawProductError x x' ε ε') := by
  refine ⟨mul_pos h.pos h'.pos, ?_, ?_⟩
  · rw [← residue_eq_iff, map_mul, map_mul, (residue_eq_iff L _ _).mpr h.congr,
      (residue_eq_iff L _ _).mpr h'.congr]
  · rw [map_mul, Complex.ofReal_mul, ← div_mul_div_comm, h.eval, h'.eval, rawProductError]
    ring

/-- The raw triple represents the product of the chosen integral lifts. -/
theorem NormalizedLift.rawProduct (red : Reduction R)
    (h : NormalizedLift f L Δ (phase s c) y x ε)
    (h' : NormalizedLift f L Δ' (phase s c') y' x' ε') :
    NormalizedLift f L (Δ * Δ') (productPhase s (multiply red L c c')) (y * y')
      (x * x') (rawProductError x x' ε ε') := by
  refine { h.mul h' with congr := ?_ }
  rw [← sub_add_sub_cancel _ (phase s c * phase s c')]
  exact dvd_add (multiply_phase red L s c c') (h.mul h').congr

/-- The second error is exactly the encoding discrepancy of the plaintext. -/
theorem NormalizedLift.plainProduct (red : Reduction R)
    (h : NormalizedLift f L Δ (phase s c) y x ε) (μ : R) (x' : ℂ) (hΔ' : 0 < Δ') :
    NormalizedLift f L (Δ * Δ') (phase s (multiplyPlain red L c μ)) (y * μ)
      (x * x') (rawProductError x x' ε (f μ / (Δ' : ℂ) - x')) := by
  have hμ : NormalizedLift f L Δ' μ μ x' (f μ / (Δ' : ℂ) - x') :=
    ⟨hΔ', by simp, by rw [add_sub_cancel]⟩
  refine { h.mul hμ with congr := ?_ }
  rw [← sub_add_sub_cancel _ (phase s (c.1 * μ, c.2 * μ))]
  refine dvd_add (phase_reducePair red L s _) ?_
  rw [show phase s (c.1 * μ, c.2 * μ) = phase s c * μ by simp only [phase]; ring]
  exact (h.mul hμ).congr

/-- Products can be accumulated at a common scale before any rounding. -/
theorem NormalizedLift.sum (t : Finset ι) (hΔ : 0 < Δ)
    {z y : ι → R} {x ε : ι → ℂ}
    (h : ∀ i ∈ t, NormalizedLift f L Δ (z i) (y i) (x i) (ε i)) :
    NormalizedLift f L Δ (∑ i ∈ t, z i) (∑ i ∈ t, y i)
      (∑ i ∈ t, x i) (∑ i ∈ t, ε i) := by
  refine ⟨hΔ, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i hi => (h i hi).congr
  · rw [map_sum, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (div_eq_mul_inv _ _).symm.trans (h i hi).eval

/-- The factors may have different scales across summands, provided the
scale of every product is the same. -/
theorem NormalizedLift.sum_rawProduct (red : Reduction R) (t : Finset ι)
    {δ δ' : ι → ℝ} {c c' : ι → R × R} {y y' : ι → R} {x x' ε ε' : ι → ℂ}
    (hΔ : 0 < Δ) (hs : ∀ i ∈ t, δ i * δ' i = Δ)
    (h : ∀ i ∈ t, NormalizedLift f L (δ i) (phase s (c i)) (y i) (x i) (ε i))
    (h' : ∀ i ∈ t, NormalizedLift f L (δ' i) (phase s (c' i)) (y' i) (x' i) (ε' i)) :
    NormalizedLift f L Δ (productPhase s (∑ i ∈ t, multiply red L (c i) (c' i)))
      (∑ i ∈ t, y i * y' i) (∑ i ∈ t, x i * x' i)
      (∑ i ∈ t, rawProductError (x i) (x' i) (ε i) (ε' i)) := by
  rw [productPhase_sum]
  refine NormalizedLift.sum t hΔ ?_
  intro i hi
  rw [← hs i hi]
  exact (h i hi).rawProduct red (h' i hi)

/-- Processing a representative may change both the modulus and the scale.
Its normalized discrepancy adds to the existing error. -/
theorem NormalizedLift.process (h : NormalizedLift f L Δ z y x ε)
    (hΔ' : 0 < Δ') (hy' : (n : R) ∣ z' - y') {A : ℂ}
    (hA : f y' / (Δ' : ℂ) - f y / (Δ : ℂ) = A) :
    NormalizedLift f n Δ' z' y' x (ε + A) := by
  refine ⟨hΔ', hy', ?_⟩
  rw [← add_assoc, ← h.eval, ← hA, add_sub_cancel]

/-- Pointwise bound including any additive discrepancy after multiplication. -/
theorem norm_rawProductError_add_le (x x' : ℂ) {A : ℂ} {u v w : ℝ}
    (hu : ‖ε‖ ≤ u) (hv : ‖ε'‖ ≤ v) (hw : ‖A‖ ≤ w) :
    ‖rawProductError x x' ε ε' + A‖ ≤ ‖x‖ * v + ‖x'‖ * u + u * v + w := by
  refine (norm_add_le _ _).trans (add_le_add ?_ hw)
  unfold rawProductError
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)

/-- Squaring uses a single input bound. -/
theorem norm_rawSquareError_add_le (x : ℂ) {A : ℂ} {u w : ℝ}
    (hu : ‖ε‖ ≤ u) (hw : ‖A‖ ≤ w) :
    ‖rawProductError x x ε ε + A‖ ≤ 2 * ‖x‖ * u + u ^ 2 + w := by
  rw [two_mul, add_mul, sq]
  exact norm_rawProductError_add_le x x hu hu hw

/-- The discrepancy is computed from the actual processed lift. -/
theorem NormalizedLift.processedProduct_bound
    (h : NormalizedLift f L Δ z y (x * x') (rawProductError x x' ε ε'))
    (hΔ' : 0 < Δ') (hy' : (n : R) ∣ z' - y')
    {u v w : ℝ} (hu : ‖ε‖ ≤ u) (hv : ‖ε'‖ ≤ v)
    (hw : ‖f y' / (Δ' : ℂ) - f y / (Δ : ℂ)‖ ≤ w) :
    ∃ E : ℂ, NormalizedLift f n Δ' z' y' (x * x') E ∧
      ‖E‖ ≤ ‖x‖ * v + ‖x'‖ * u + u * v + w :=
  ⟨_, h.process hΔ' hy' rfl, norm_rawProductError_add_le x x' hu hv hw⟩

end RSFBase.HomomorphicEncryption
