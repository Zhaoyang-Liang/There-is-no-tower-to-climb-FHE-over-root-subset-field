import Artifact.Article.Orders.CoefficientQuotient
import Artifact.Article.Fields.Signature
import Artifact.Article.Orders.Duality
import Artifact.Support.NumberTheory.Covolume

/-! # Covolume and normalization of the coefficient order -/

noncomputable section

namespace RSF

open RSFBase RootSubsetFields Module
open scoped Pointwise ComplexConjugate

/-- The discriminant exponent divided by the field degree. -/
theorem choose_discr_ratio {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k < m) :
    ((m - 2).choose (k - 1) : ℝ) / (m.choose k : ℝ) =
      (k : ℝ) * (m - (k : ℝ)) / ((m : ℝ) * (m - 1)) := by
  have h₁ : (m - 2).choose (k - 1) * (m - 1) = (m - 1).choose (k - 1) * (m - k) := by
    have h := Nat.choose_mul_succ_eq (m - 2) (k - 1)
    rwa [show m - 2 + 1 = m - 1 by omega, show m - 1 - (k - 1) = m - k by omega] at h
  have h₂ : m * (m - 1).choose (k - 1) = m.choose k * k := by
    have h := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
    rwa [show m - 1 + 1 = m by omega, show k - 1 + 1 = k by omega] at h
  have he : (m - 2).choose (k - 1) * (m * (m - 1)) = k * (m - k) * m.choose k := by
    rw [mul_left_comm, h₁, ← mul_assoc, h₂]
    ring
  have hN : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkm.le
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  rw [div_eq_div_iff hN.ne' (by positivity)]
  rw [← Nat.cast_sub hkm.le, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ m by omega)]
  exact_mod_cast he

variable {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card) (hkm : T.card < m)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (coefficientRing (root (trinomial m)) T))

omit [DecidableEq ι] in
include hm hev b in
theorem coefficientBasis_card : Fintype.card ι = m.choose T.card := by
  let _ := coefficientRing_fraction (root (trinomial m)) T
  let j : (trinomial m).SplittingField →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨_, hd, _⟩ := embeddings hm hev T j
  exact (orderBasis_card _ b).trans hd

include hm hev hk in
/-- The Gram determinant in all coordinates equals the absolute discriminant. -/
theorem coefficientGram_det :
    (orderGram _ b).det = |(Algebra.discr ℤ b : ℝ)| ∧
    |(Algebra.discr ℤ b : ℝ)| =
      (trinomialDiscFactor m : ℝ) ^ ((m - 2).choose (T.card - 1)) := by
  let _ := coefficientRing_fraction (root (trinomial m)) T
  refine ⟨orderGram_det _ b, ?_⟩
  rw [coefficientRing_discr hm hev T hk b, Int.cast_pow, abs_pow, ← Int.cast_abs,
    abs_intTrinomial_discr hm hev]

include hm hev hk in
theorem coefficientCovolume :
    gramCovolume (orderGram _ b) =
      (trinomialDiscFactor m : ℝ) ^ (((m - 2).choose (T.card - 1) : ℝ) / 2) := by
  obtain ⟨hG, hD⟩ := coefficientGram_det hm hev T hk b
  have hp : 0 < (trinomialDiscFactor m : ℝ) := by exact_mod_cast trinomialDiscFactor_pos hm
  rw [gramCovolume, hG, hD, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hp.le, mul_one_div]

include hm hev hk hkm in
/-- The index times the square root of the absolute field discriminant. -/
theorem coefficientCovolume_index {c : ℕ} {d : ℤ} (hc : 0 < c) (hd : Squarefree d)
    (hD : (intTrinomial m).discr = (c : ℤ) ^ 2 * d) :
    let K := rootField (trinomial m) T
    let _ : NumberField K := NumberField.mk
    gramCovolume (orderGram _ b) =
      (c : ℝ) ^ ((m - 2).choose (T.card - 1)) * Real.sqrt |(NumberField.discr K : ℝ)| := by
  intro K inst
  let _ := coefficientRing_fraction (root (trinomial m)) T
  obtain ⟨i, hi, _, hindex, _, _⟩ := coefficientOrderQuotient hm hev T hk hkm hc hd hD
  rw [gramCovolume, orderGram_det, order_discr_eq_index_sq_mul_discr _ b i hi, hindex]
  push_cast
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

private theorem sqrt_rpow_ratio {D : ℝ} (hD : 0 ≤ D) (s N : ℕ) :
    (D ^ s) ^ (1 / (2 * (N : ℝ))) / Real.sqrt N =
      Real.sqrt ((D ^ ((s : ℝ) / N)) / N) := by
  rw [Real.sqrt_div' _ (Nat.cast_nonneg N), ← Real.rpow_natCast_mul hD,
    Real.sqrt_eq_rpow (D ^ ((s : ℝ) / N)), ← Real.rpow_mul hD]
  congr 2
  ring

include hm hev hk hkm in
/-- Both formulas for the Nth root of the covolume with the averaged inner product. -/
theorem coefficientCovolume_normalized :
    let N := m.choose T.card
    let v := gramCovolume ((N : ℝ)⁻¹ • orderGram _ b) ^ ((N : ℝ)⁻¹)
    v = |(Algebra.discr ℤ b : ℝ)| ^ (1 / (2 * (N : ℝ))) / Real.sqrt N ∧
    v = Real.sqrt (((trinomialDiscFactor m : ℝ) ^
      ((T.card : ℝ) * (m - (T.card : ℝ)) / ((m : ℝ) * (m - 1)))) / N) := by
  intro N v
  obtain ⟨hG, hD⟩ := coefficientGram_det hm hev T hk b
  have hp : 0 < (trinomialDiscFactor m : ℝ) := by exact_mod_cast trinomialDiscFactor_pos hm
  have hroot := normalized_gramCovolume_root (orderGram _ b) (by rw [hG]; exact abs_nonneg _)
    (coefficientBasis_card hm hev T b) (Nat.choose_pos hkm.le)
  rw [hG] at hroot
  refine ⟨hroot, hroot.trans ?_⟩
  rw [hD, sqrt_rpow_ratio hp.le, choose_discr_ratio hm hk hkm]

include hm hev hk hkm in
/-- Averaging multiplies the Euclidean dual by N. Its expression through
the principal trace dual uses the same resultant as the original pairing. -/
theorem coefficientDual_normalized {τ : Type} [Fintype τ]
    (e : τ ≃ (rootField (trinomial m) T →ₐ[ℚ] ℂ)) :
    let A := coefficientRing (root (trinomial m)) T
    let K := rootField (trinomial m) T
    let ρ := (trinomialResultant m T).val
    let N := m.choose T.card
    orderTraceDual A = ρ⁻¹ • (A : Set K) ∧
    averagedOrderEuclideanDual e A N = (N : ℝ) • orderEuclideanDual e A ∧
    averagedOrderEuclideanDual e A N =
      (N : ℝ) • ((fun (y : K) t => conj (e t y)) '' (ρ⁻¹ • (A : Set K))) := by
  intro A K ρ N
  have h := traceDual hm hev T hk
  have he := averagedOrderEuclideanDual_eq_smul e A (Nat.choose_pos hkm.le)
  exact ⟨h.1, he, he.trans (congrArg ((N : ℝ) • ·) (h.2 e))⟩

include hm hev hk in
/-- At odd levels there are no real embeddings. Keeping one complex
coordinate per conjugate pair halves squared lengths and scales volume by 2^(-N/2). -/
theorem coefficientCovolume_representatives (hodd : Odd T.card) :
    let N := m.choose T.card
    ∃ e : Fin (N / 2) × Bool ≃ (rootField (trinomial m) T →ₐ[ℚ] ℂ),
      (∀ t, (starRingEnd ℂ).toRatAlgHom.comp (e (t, false)) = e (t, true)) ∧
      (∀ v ∈ embeddingRealSpace e, ∑ t, ‖v (t, false)‖ ^ 2 = (∑ t, ‖v t‖ ^ 2) / 2) ∧
      let G := coordinateGram (fun t => e (t, false)) (fun i => (b i).val)
      gramCovolume G = gramCovolume (orderGram _ b) / (2 : ℝ) ^ ((N : ℝ) / 2) ∧
      gramCovolume G = (trinomialDiscFactor m : ℝ) ^
        (((m - 2).choose (T.card - 1) : ℝ) / 2) / (2 : ℝ) ^ ((N : ℝ) / 2) := by
  intro N
  let j : (trinomial m).SplittingField →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨e, he⟩ := odd_embedding_pairs hm hev T hodd j
  refine ⟨e, he, representative_norm_sq e he, ?_⟩
  intro G
  have h := representative_covolume e he _ b
  rw [coefficientBasis_card hm hev T b] at h
  exact ⟨h, by rw [h, coefficientCovolume hm hev T hk b]⟩

end RSF
