import Artifact.Article.Bases.ChangePolynomial
import Artifact.Article.Bases.RowNorms
import Artifact.Article.Fields.RootLabels
import Artifact.Support.Analysis.ChangeCostIntegral
import Artifact.Support.Analysis.ChangeNorm
import Artifact.Support.LinearAlgebra.SparseColumns

/-! # Cost and Euclidean norms of the integral change of basis -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Set Matrix Module
open scoped Matrix.Norms.L2Operator Real

variable {m k : ℕ}

/-- A choice of positive lower constant independent of m. -/
def inverseChangeConstant (k : ℕ) : ℝ :=
  ((10 : ℝ) ^ k)⁻¹ / (k.factorial * (4 : ℝ) ^ k) / (2 + 4 * π * k) ^ k.choose 2

theorem inverseChangeConstant_pos (k : ℕ) : 0 < inverseChangeConstant k := by
  have hf := Nat.factorial_pos k
  unfold inverseChangeConstant
  positivity

/-- The norm is the operator norm induced by the Euclidean vector norm.
The two programs use only zero, copies, additions and subtractions. -/
def ChangeBounds (R : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℤ) : Prop :=
  let D := R.map (algebraMap ℤ ℂ)
  let n := (1 + k.choose 2 * k ^ k) * m.choose k
  IsUnit R ∧
    AddCost n (fun i u => u i) (fun i u => (D *ᵥ u) i) ∧
    AddCost n (fun i u => u i) (fun i u => (D⁻¹ *ᵥ u) i) ∧
    1 ≤ ‖D‖ ∧ ‖D‖ ≤ (2 : ℝ) ^ k.choose 2 ∧
    inverseChangeConstant k * (m : ℝ) ^ k.choose 2 ≤ ‖D⁻¹‖ ∧
    ‖D⁻¹‖ ≤ Real.sqrt k.factorial * (m : ℝ) ^ k.choose 2

/-- The same operation bound works for integer coefficients acting on
any additive commutative group, including modular coefficient rings. -/
theorem ChangeBounds.addCost {R : Matrix (powersetCard (Fin m) k)
    (powersetCard (Fin m) k) ℤ} (hc : ChangeBounds R) (G : Type*) [AddCommGroup G] :
    let n := (1 + k.choose 2 * k ^ k) * m.choose k
    AddCost n (fun i u => u i)
      (fun j (u : powersetCard (Fin m) k → G) => ∑ i, R j i • u i) ∧
    AddCost n (fun i u => u i)
      (fun j (u : powersetCard (Fin m) k → G) => ∑ i, R⁻¹ j i • u i) := by
  obtain ⟨hu, hf, hi, _⟩ := hc
  exact ⟨AddCost.zsmul_of_int_mulVec G R (AddCost.of_complex_mulVec R hf),
    AddCost.zsmul_of_int_mulVec G R⁻¹
      (AddCost.of_complex_inv_mulVec R ((isUnit_iff_isUnit_det R).mp hu) hi)⟩

/-- Any change of integral coordinates obeying the two evaluation identities
satisfies the same bounds. -/
theorem changeBounds_of_evaluation (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    {v : Fin m → ℂ} (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i)
    (R : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℤ)
    (hu : IsUnit R) (he : monomialMatrix h v = schurMatrix h v * R.map (algebraMap ℤ ℂ)) :
    ChangeBounds R := by
  let D := R.map (algebraMap ℤ ℂ)
  have hD : IsUnit D.det := (isUnit_iff_isUnit_det D).mp (hu.map (algebraMap ℤ ℂ).mapMatrix)
  have hp := changeBasis_polynomial h (sector_labeling_injective hv) D he
  obtain ⟨h₁, h₂⟩ := changeCost_linear h D hp hD
  obtain ⟨hf, hi⟩ := changeNorm_bounds h D hD hp
  have ho := one_le_changeNorm h D hD (fun i j => ⟨R i j, rfl⟩)
  refine ⟨hu, h₁, h₂, ho, hf, ?_, hi⟩
  obtain ⟨T, hT⟩ := exists_consecutive h
  apply (consecutive_row_ratio hm hev h hr hv hT).1.trans
  have hs : monomialMatrix h v * D⁻¹ = schurMatrix h v := by
    rw [he, Matrix.mul_assoc, mul_nonsing_inv D hD, Matrix.mul_one]
  have hN : (0 : ℝ) < m.choose k := Nat.cast_pos.mpr (Nat.choose_pos h)
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hM := lt_of_lt_of_le
    (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hfac)) (Real.sqrt_pos.mpr hN))
    (monomialMatrix_row_bounds hm hev h hr T).1
  exact (show rowRatio h v T ≤ ‖D⁻¹‖ from by
    simpa only [rowRatio, hs] using row_norm_ratio_le_l2_opNorm (monomialMatrix h v) D⁻¹ T hM)

/-- Lemma 23 for the integral monomial and Schur bases constructed from
the roots. The embedding and the numbering are chosen internally. -/
theorem integralChangeBounds (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (T : Finset (Roots (trinomial m))) (t : Fin k ↪ Roots (trinomial m))
    (ht : Finset.univ.map t = T) :
    ∃ b s : Basis (RectTuple k m) ℤ (coefficientRing (root (trinomial m)) T),
      (∀ a, ((b a).val : (trinomial m).SplittingField) =
        monomialSymmValue (fun i => (a i).val) (root (trinomial m) ∘ t)) ∧
      (∀ a, ((s a).val : (trinomial m).SplittingField) =
        schurValue a (root (trinomial m) ∘ t)) ∧
      ChangeBounds ((s.reindex (tupleSubsetEquiv h)).toMatrix (b.reindex (tupleSubsetEquiv h))) := by
  let j : (trinomial m).SplittingField →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := splittingFieldLabels hm hev j
  let v := j ∘ root (trinomial m) ∘ g
  have hr : ∀ i, v i ^ m - v i + 2 = 0 :=
    fun i => complexRoot_equation (rootsEquivVia (trinomial m) j (g i))
  have hv : ∀ i, sectorCenter m (v i) = indexedCenter i := fun i => (hg i).2
  obtain ⟨b, s, _, hb, hs, _, _, _, hu, he, _⟩ :=
    trinomial_evaluationByMinors hm hev h T t ht g j
  exact ⟨b, s, hb, hs, changeBounds_of_evaluation hm hev h hr hv _ hu he⟩

end RSF
