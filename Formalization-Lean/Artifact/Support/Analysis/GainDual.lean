import Artifact.Support.Analysis.GainPenalty
import Artifact.Support.Analysis.ProportionalGains
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Separable dual and its gradient for the gain policy -/

noncomputable section
namespace RSFBase
open Matrix Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Scale each original constraint to have right hand side one after
averaging over the input coordinates. -/
def gainDualMatrix (A : Matrix ι κ ℝ) (r : ι → ℝ) (H : ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => (Fintype.card ι : ℝ) * A i j * r i / H

def gainObjective (v : ι → ℝ) : ℝ :=
  (∑ i, gainPenalty (v i)) / (Fintype.card ι : ℝ)

def gainLagrangian (K : Matrix ι κ ℝ) (y : κ → ℝ) (v : ι → ℝ) : ℝ :=
  gainObjective v + ∑ j, y j * ((Kᵀ *ᵥ v) j / (Fintype.card ι : ℝ) - 1)

def gainDualWeights (K : Matrix ι κ ℝ) (y : κ → ℝ) (i : ι) : ℝ :=
  gainResponse ((K *ᵥ y) i)

def negativeGainDual (K : Matrix ι κ ℝ) (y : κ → ℝ) : ℝ :=
  (∑ j, y j) - (∑ i, gainValue ((K *ᵥ y) i)) / (Fintype.card ι : ℝ)

def gainDualSlack (K : Matrix ι κ ℝ) (y : κ → ℝ) (j : κ) : ℝ :=
  1 - (Kᵀ *ᵥ gainDualWeights K y) j / (Fintype.card ι : ℝ)

omit [Fintype κ] in
theorem gainDualMatrix_constraint [Nonempty ι] (A : Matrix ι κ ℝ) (r v : ι → ℝ)
    (H : ℝ) (j : κ) :
    ((gainDualMatrix A r H)ᵀ *ᵥ v) j / (Fintype.card ι : ℝ) =
      (∑ i, A i j * r i * v i) / H := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [Matrix.mulVec, dotProduct, transpose_apply, gainDualMatrix, Matrix.of_apply,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_eq_mul_div, div_right_comm]
  congr 1
  rw [mul_assoc, mul_assoc, mul_assoc, mul_div_cancel_left₀ _ hn]

omit [Fintype κ] in
theorem gainDualMatrix_constraint_iff [Nonempty ι] (A : Matrix ι κ ℝ) (r v : ι → ℝ)
    {H : ℝ} (hH : 0 < H) (j : κ) :
    ((gainDualMatrix A r H)ᵀ *ᵥ v) j / (Fintype.card ι : ℝ) ≤ 1 ↔
      (∑ i, A i j * r i * v i) ≤ H := by
  rw [gainDualMatrix_constraint, div_le_iff₀ hH, one_mul]

/-- Moving the constraint multipliers inside the average separates the
Lagrangian into independent scalar problems. -/
theorem gainLagrangian_separate (K : Matrix ι κ ℝ) (y : κ → ℝ) (v : ι → ℝ) :
    gainLagrangian K y v =
      (∑ i, gainCost ((K *ᵥ y) i) (v i)) / (Fintype.card ι : ℝ) - ∑ j, y j := by
  have he : ∑ j, y j * (Kᵀ *ᵥ v) j = ∑ i, (K *ᵥ y) i * v i := by
    change y ⬝ᵥ (Kᵀ *ᵥ v) = (K *ᵥ y) ⬝ᵥ v
    rw [dotProduct_mulVec, vecMul_transpose]
  simp only [gainLagrangian, gainObjective, gainCost, mul_sub, mul_one, ← mul_div_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, he, add_div, add_sub_assoc]

omit [Fintype ι] in
theorem gainDualWeights_mem (K : Matrix ι κ ℝ) (y : κ → ℝ) (i : ι) :
    gainDualWeights K y i ∈ gainInterval :=
  gainResponse_mem _

theorem negativeGainDual_eq (K : Matrix ι κ ℝ) (y : κ → ℝ) :
    -negativeGainDual K y = gainLagrangian K y (gainDualWeights K y) := by
  rw [gainLagrangian_separate, negativeGainDual, neg_sub]
  rfl

/-- The selector minimizes the entire Lagrangian, for arbitrary prices. -/
theorem negativeGainDual_isLeast (K : Matrix ι κ ℝ) (y : κ → ℝ) :
    IsLeast {a : ℝ | ∃ v : ι → ℝ, (∀ i, v i ∈ gainInterval) ∧ gainLagrangian K y v = a}
      (-negativeGainDual K y) := by
  refine ⟨⟨gainDualWeights K y, gainDualWeights_mem K y, (negativeGainDual_eq K y).symm⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [negativeGainDual, neg_sub, gainLagrangian_separate]
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => gainValue_le _ (hv i)) (Nat.cast_nonneg _)) _

theorem gainDualWeights_strict_min [Nonempty ι] (K : Matrix ι κ ℝ) (y : κ → ℝ)
    {v : ι → ℝ} (hv : ∀ i, v i ∈ gainInterval) (hne : v ≠ gainDualWeights K y) :
    gainLagrangian K y (gainDualWeights K y) < gainLagrangian K y v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  rw [← negativeGainDual_eq, negativeGainDual, neg_sub, gainLagrangian_separate]
  exact sub_lt_sub_right (div_lt_div_of_pos_right
    (Finset.sum_lt_sum (fun i _ => gainValue_le _ (hv i))
      ⟨j, Finset.mem_univ _, gainResponse_strict_min _ (hv j) hj⟩)
      (Nat.cast_pos.mpr Fintype.card_pos)) _

/-- A nonnegative multiplier provides a lower bound on the original
objective whenever the original unscaled constraints are feasible. -/
theorem gainDual_weak [Nonempty ι] (A : Matrix ι κ ℝ) (r : ι → ℝ)
    {H : ℝ} (hH : 0 < H) {y : κ → ℝ} (hy : ∀ j, 0 ≤ y j)
    {v : ι → ℝ} (hv : ∀ i, v i ∈ gainInterval) (hb : ∀ j, (∑ i, A i j * r i * v i) ≤ H) :
    -negativeGainDual (gainDualMatrix A r H) y ≤ gainObjective v := by
  apply ((negativeGainDual_isLeast (gainDualMatrix A r H) y).2 ⟨v, hv, rfl⟩).trans
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (hy j)
      (sub_nonpos.mpr ((gainDualMatrix_constraint_iff A r v hH j).mpr (hb j))))

/-- Dot product as a continuous real linear functional. -/
def gainFunctional (a : κ → ℝ) : (κ → ℝ) →L[ℝ] ℝ :=
  ∑ j, a j • (ContinuousLinearMap.proj j : (κ → ℝ) →L[ℝ] ℝ)

theorem gainFunctional_apply (a z : κ → ℝ) : gainFunctional a z = a ⬝ᵥ z := by
  simp only [gainFunctional, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

theorem gainDualSlack_apply (K : Matrix ι κ ℝ) (y z : κ → ℝ) :
    gainFunctional (gainDualSlack K y) z =
      (∑ j, z j) - (∑ i, gainDualWeights K y i * (K *ᵥ z) i) / (Fintype.card ι : ℝ) := by
  have he : (∑ i, gainDualWeights K y i * (K *ᵥ z) i) =
      ∑ j, (Kᵀ *ᵥ gainDualWeights K y) j * z j := by
    change gainDualWeights K y ⬝ᵥ (K *ᵥ z) = (Kᵀ *ᵥ gainDualWeights K y) ⬝ᵥ z
    rw [dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [gainFunctional_apply, he]
  simp only [dotProduct, gainDualSlack, sub_mul, one_mul, div_mul_eq_mul_div,
    Finset.sum_sub_distrib, Finset.sum_div]

/-- Fréchet differential for the negative dual. This is valid on the
whole space and hence also at boundary points of the nonnegative orthant. -/
theorem hasFDerivAt_negativeGainDual (K : Matrix ι κ ℝ) (y : κ → ℝ) :
    HasFDerivAt (negativeGainDual K) (gainFunctional (gainDualSlack K y)) y := by
  let a : κ → (κ → ℝ) →L[ℝ] ℝ := fun j => ContinuousLinearMap.proj j
  have h₁ : HasFDerivAt (fun z : κ → ℝ => ∑ j, z j) (∑ j, a j) y :=
    HasFDerivAt.fun_sum fun j _ => hasFDerivAt_apply j y
  let b : ι → (κ → ℝ) →L[ℝ] ℝ := fun i => gainDualWeights K y i • gainFunctional (K i)
  have h₂ : HasFDerivAt (fun z : κ → ℝ => ∑ i, gainValue ((K *ᵥ z) i)) (∑ i, b i) y := by
    refine HasFDerivAt.fun_sum (A := fun i z => gainValue ((K *ᵥ z) i)) (fun i _ => ?_)
    have hf : HasFDerivAt (fun z => (K *ᵥ z) i) (gainFunctional (K i)) y := by
      have he : (fun z => (K *ᵥ z) i) = ⇑(gainFunctional (K i)) :=
        funext fun z => (gainFunctional_apply _ _).symm
      rw [he]
      exact ContinuousLinearMap.hasFDerivAt _
    exact (hasDerivAt_gainValue _).comp_hasFDerivAt y hf
  convert! h₁.fun_sub (h₂.const_mul (Fintype.card ι : ℝ)⁻¹) using 1
  · funext z
    rw [negativeGainDual, div_eq_inv_mul]
  · ext z
    rw [gainDualSlack_apply, div_eq_inv_mul]
    simp only [a, b, _root_.sub_apply, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      gainFunctional_apply]
    rfl

/-- In Euclidean coordinates the gradient equals the normalized slack,
with the clipped optimizer evaluated at the current multiplier. -/
theorem hasGradientAt_negativeGainDual (K : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) :
    HasGradientAt (fun z : EuclideanSpace ℝ κ => negativeGainDual K z.ofLp)
      (WithLp.toLp 2 (fun j => 1 - (Kᵀ *ᵥ gainDualWeights K y.ofLp) j /
        (Fintype.card ι : ℝ))) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let e := EuclideanSpace.equiv κ ℝ
  convert! (hasFDerivAt_negativeGainDual K (e y)).comp y e.hasFDerivAt using 1
  ext z
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_toLp, ContinuousLinearMap.comp_apply, gainFunctional_apply, dotProduct_comm]
  simp only [star_trivial]
  rfl

/-- Any price vector gives strictly positive weights. Their normalization
therefore saturates the maximum load constraint even away from optimality. -/
theorem gainDualWeights_normalize [Nonempty κ] {A : Matrix ι κ ℝ} {r : ι → ℝ}
    {ρ θ : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA' : ∃ i j, 0 < A i j)
    (hr : ∀ i, 0 < r i) (hρ : 0 < ρ) (hθ : 0 < θ) (y : κ → ℝ) :
    let H := gainLoad A r
    let v := gainDualWeights (gainDualMatrix A r H) y
    let u := fun i => r i * v i
    let t := normalizeGains A ρ θ u
    (∀ i, 0 < t i) ∧ ρ * gainLoad A t = θ ∧
      ∀ i, r i / t i = (ρ * gainLoad A u / θ) / v i := by
  intro H v u t
  have hv (i) : 0 < v i := (show (0 : ℝ) < 0.65 by norm_num).trans_le
    (gainDualWeights_mem (gainDualMatrix A r H) y i).1
  exact normalizedRelativeGains_spec hA hA' hρ hθ hr hv

/-- Derivative of the averaged scalar summand in the separated Lagrangian. -/
theorem hasDerivAt_gainSummand (K : Matrix ι κ ℝ) (y : κ → ℝ) (i : ι) (v : ℝ) :
    HasDerivAt (fun w => gainCost ((K *ᵥ y) i) w / (Fintype.card ι : ℝ))
      (((K *ᵥ y) i - 20 * v * Real.exp (10 * (1 - v ^ 2))) / (Fintype.card ι : ℝ)) v :=
  (hasDerivAt_gainCost _ _).div_const _

/-- Recover the original constraint slack in the unscaled coordinates. -/
theorem gainDualSlack_unscaled [Nonempty ι] (A : Matrix ι κ ℝ) (r : ι → ℝ)
    (H : ℝ) (y : κ → ℝ) (j : κ) :
    let K := gainDualMatrix A r H
    gainDualSlack K y j = 1 - (∑ i, A i j * r i * gainDualWeights K y i) / H := by
  intro K
  unfold gainDualSlack
  exact congrArg (fun x => 1 - x) (gainDualMatrix_constraint A r (gainDualWeights K y) H j)

end RSFBase
