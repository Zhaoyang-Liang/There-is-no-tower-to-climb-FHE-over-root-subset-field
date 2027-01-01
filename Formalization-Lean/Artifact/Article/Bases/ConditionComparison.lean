import Artifact.Article.Bases.TupleInterpolation
import Artifact.Article.Bases.MonomialTensor
import Artifact.Article.Bases.UnivariateTransform
import Artifact.Article.Bases.MonomialRowNorms
import Artifact.Support.LinearAlgebra.OperatorExtension
import Artifact.Support.Combinatorics.ChooseBounds

/-! # Comparing the condition number with the tuple extension norm -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Matrix Set
open scoped Real Matrix.Norms.L2Operator

variable {m k : ℕ}

def transformConstant := Real.exp (Real.log 4 + π / 2)

theorem transformConstant_pos : 0 < transformConstant := Real.exp_pos _

/-- The tensor map and coordinate expansion have bounded norm after scaling. -/
theorem tupleMonomial_normalized_bound (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) :
    ‖(Real.sqrt m : ℂ)⁻¹‖ ^ k * ‖tupleMonomialMatrix h v‖ ≤
      transformConstant ^ k * Real.sqrt k.factorial := by
  let c := (Real.sqrt m : ℂ)⁻¹
  let V := c • vandermonde v
  rw [← norm_pow, ← norm_smul, ← tensorPowerMatrix_mul_monomialExpansion]
  refine (l2_opNorm_mul _ _).trans (mul_le_mul ?_ (norm_monomialExpansion_le h)
    (norm_nonneg _) (pow_nonneg transformConstant_pos.le _))
  rw [norm_tensorPowerMatrix]
  exact pow_le_pow_left₀ (norm_nonneg _) (normalizedV_l2_opNorm_le hm hev hr hv) _

/-- The original transform is obtained by keeping just the increasing rows. -/
theorem monomialMatrix_le_tupleMonomialMatrix (h : k ≤ m) (v : Fin m → ℂ) :
    ‖monomialMatrix h v‖ ≤ ‖tupleMonomialMatrix h v‖ := by
  rw [← tupleMonomialMatrix_increasing h v]
  refine norm_submatrix_rows_le _ _ ?_
  intro U V e
  exact powersetCard.ofFinEmbEquiv.symm.injective (DFunLike.ext _ _ (congrFun e))

/-- The lower bound uses a single row and the comparison between m^k and N. -/
theorem monomialMatrix_norm_lower (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0) :
    (Real.sqrt (m : ℝ)) ^ k ≤
      (Real.sqrt ((k : ℝ) ^ k) * Real.sqrt k.factorial) * ‖monomialMatrix h v‖ := by
  let T := powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb h)
  have hl := (monomialMatrix_row_bounds hm hev h hr T).1.trans
    (row_norm_le_l2_opNorm (monomialMatrix h v) T)
  have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hf)] at hl
  have hcard : (m : ℝ)^k ≤ (k : ℝ)^k * (m.choose k : ℝ) := by
    exact_mod_cast pow_le_pow_mul_choose h
  have hs := Real.sqrt_le_sqrt hcard
  have he : Real.sqrt ((m : ℝ)^k) = Real.sqrt m ^ k := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    rw [← pow_two, pow_right_comm, Real.sq_sqrt (by positivity)]
  rw [Real.sqrt_mul (by positivity), he] at hs
  rw [mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _))

/-- No singular value decomposition is required. The lower coordinate
estimate and the exact tensor product identity control the inverse. -/
theorem monomialMatrix_inv_bound (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) :
    ‖(monomialMatrix h v)⁻¹‖ ≤ ((transformConstant + 1) * 2) ^ k *
      (‖(Real.sqrt m : ℂ)⁻¹‖ ^ k * ‖tupleExtension k v‖) := by
  let c := (Real.sqrt m : ℂ)⁻¹
  let V := c • vandermonde v
  have hV : IsUnit V.det := normalizedV_isUnit_det hm hv
  have he : tensorPowerMatrix k V * monomialExpansion h =
      c ^ k • (tupleExtension k v * monomialMatrix h v) := by
    rw [tupleExtension_mul_monomialMatrix h hv, tensorPowerMatrix_mul_monomialExpansion]
  have hl := norm_inv_le_of_extension _ _ _ _ _ (isUnit_det_tensorPowerMatrix k V hV)
    (isUnit_det_monomialMatrix h hv) (fun u => (sum_sq_monomialExpansion_bounds h u).1) he
  rw [norm_tensorPowerMatrix_inv _ _ hV, norm_pow] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (normalizedV_inv_l2_opNorm_le hm hev hr hv) _)
    (by positivity))

/-- A comparison factor for the lower estimate of the condition number. -/
def conditionLowerFactor (k : ℕ) : ℝ :=
  (transformConstant ^ k * Real.sqrt k.factorial) *
    (Real.sqrt ((k : ℝ)^k) * Real.sqrt k.factorial)

/-- A comparison factor for the upper estimate of the condition number. -/
def conditionUpperFactor (k : ℕ) : ℝ :=
  (transformConstant ^ k * Real.sqrt k.factorial) * ((transformConstant + 1) * 2) ^ k

theorem condition_compare_extension (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) :
    let κ := ‖monomialMatrix h v‖ * ‖(monomialMatrix h v)⁻¹‖
    ‖tupleExtension k v‖ ≤ conditionLowerFactor k * κ ∧
    κ ≤ conditionUpperFactor k * ‖tupleExtension k v‖ := by
  intro κ
  let c := (Real.sqrt m : ℂ)⁻¹
  let M := monomialMatrix h v
  let W := tupleMonomialMatrix h v
  let E := tupleExtension k v
  let A := transformConstant ^ k * Real.sqrt k.factorial
  let D := Real.sqrt ((k : ℝ) ^ k) * Real.sqrt k.factorial
  let B := ((transformConstant + 1) * 2) ^ k
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg transformConstant_pos.le _) (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := pow_nonneg (by have := transformConstant_pos; positivity) _
  have hu : ‖c‖ ^ k * ‖W‖ ≤ A := tupleMonomial_normalized_bound hm hev h v hr hv
  constructor
  · have hW : ‖W‖ ≤ A * (Real.sqrt m) ^ k := by
      rw [show ‖c‖ = (Real.sqrt m)⁻¹ by
        unfold c
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)], inv_pow, inv_mul_le_iff₀
          (pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) _)] at hu
      exact hu.trans_eq (mul_comm _ _)
    have hstep : ‖W‖ ≤ A * (D * ‖M‖) := hW.trans
      (mul_le_mul_of_nonneg_left (monomialMatrix_norm_lower hm hev h v hr) hA)
    change ‖tupleExtension k v‖ ≤ A * D * (‖M‖ * ‖M⁻¹‖)
    rw [tupleExtension_eq_mul_inv h hv]
    refine (l2_opNorm_mul W M⁻¹).trans ?_
    rw [← mul_assoc, mul_assoc A]
    exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
  · have hi : ‖M⁻¹‖ ≤ B * (‖c‖ ^ k * ‖E‖) := monomialMatrix_inv_bound hm hev h v hr hv
    have hM : ‖c‖ ^ k * ‖M‖ ≤ A :=
      (mul_le_mul_of_nonneg_left (monomialMatrix_le_tupleMonomialMatrix h v)
        (by positivity : 0 ≤ ‖c‖ ^ k)).trans hu
    calc
      κ ≤ ‖M‖ * (B * (‖c‖ ^ k * ‖E‖)) := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ = (‖c‖ ^ k * ‖M‖) * B * ‖E‖ := by ring
      _ ≤ A * B * ‖E‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM hB) (norm_nonneg _)

end RSF
