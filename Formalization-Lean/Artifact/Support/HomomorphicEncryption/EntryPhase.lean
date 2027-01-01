import Artifact.Support.LinearAlgebra.PeriodicTransform
import Artifact.Support.HomomorphicEncryption.FreshPhase
import Mathlib.LinearAlgebra.Matrix.Basis

/-! # Integral overflow and deterministic entry bounds in two bases -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Matrix Module

variable {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι] {q : ℕ}

/-- The unreduced phase differs from the centered one by q times an order
element. In any other integral basis the shift is still an integral vector. -/
theorem entryPhase_overflow (B C : Basis ι ℤ A) (hq : 0 < q) (s : A) (c : A × A) :
    let v := decrypt B q s c
    let R := C.toMatrix B
    let L := Algebra.leftMulMatrix B s
    ∃ u : A, phase s c = v + (q : A) * u ∧
      normalizedPhase R q ((B.repr c.1 : ι → ℤ) + L *ᵥ B.repr c.2) =
        normalizedPhase R q (B.repr v) + fun i => (C.repr u i : ℝ) := by
  intro v R L
  have hd : (q : A) ∣ phase s c - v := by
    rw [← neg_sub, dvd_neg]
    exact dvd_basisCenter_sub B q (phase s c)
  obtain ⟨u, hu⟩ := hd
  have hphase : phase s c = v + (q : A) * u := by rw [← hu, add_sub_cancel]
  have he : (B.repr c.1 : ι → ℤ) + L *ᵥ B.repr c.2 = (B.repr (phase s c) : ι → ℤ) := by
    unfold L
    rw [Algebra.leftMulMatrix_mulVec_repr, phase, mul_comm s, map_add]
    rfl
  refine ⟨u, hphase, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by positivity
  unfold R normalizedPhase
  rw [he, Basis.toMatrix_mulVec_repr B C, Basis.toMatrix_mulVec_repr B C, hphase,
    ← Int.cast_natCast q, ← zsmul_eq_mul]
  funext i
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div, mul_div_cancel_left₀ _ hq', Pi.add_apply]

omit [DecidableEq ι] in
/-- The complex form of the same normalized real coefficients. -/
theorem normalizedPhase_complex (R : Matrix ι ι ℤ) (q : ℕ) (v : ι → ℤ) :
    (fun i => (normalizedPhase R q v i : ℂ)) =
      R.map (algebraMap ℤ ℂ) *ᵥ fun i => (v i : ℂ) / q := by
  have hm : R.map (algebraMap ℤ ℂ) *ᵥ (fun i => (v i : ℂ)) =
      (fun i => ((R *ᵥ v) i : ℂ)) := by
    exact funext fun i => ((algebraMap ℤ ℂ).map_mulVec R v i).symm
  funext i
  simp only [normalizedPhase, Complex.ofReal_div, Complex.ofReal_intCast, Int.cast_natCast]
  change ((fun j => ((R *ᵥ v) j : ℂ)) i) / q = _
  rw [← hm]
  simp only [mulVec, dotProduct, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

/-- The change of basis identifies the two inverse evaluations. -/
theorem change_mul_inverse {M S U : Matrix ι ι ℂ} (he : M = S * U) (hM : IsUnit M.det) :
    U * M⁻¹ = S⁻¹ := by
  have hS : IsUnit S.det := isUnit_of_mul_isUnit_left
    (show IsUnit (S.det * U.det) by rw [← det_mul, ← he]; exact hM)
  calc
    U * M⁻¹ = (S⁻¹ * S) * (U * M⁻¹) := by rw [nonsing_inv_mul _ hS, one_mul]
    _ = S⁻¹ * ((S * U) * M⁻¹) := by rw [Matrix.mul_assoc, Matrix.mul_assoc S]
    _ = S⁻¹ := by rw [← he, mul_nonsing_inv _ hM, mul_one]

/-- With bounds p on the input slots, take the maximum weighted sum of
absolute entries among the rows of the inverse evaluation matrix. -/
def inverseRowBound (M : Matrix ι ι ℂ) (p : ι → ℝ) : ℝ :=
  ⨆ i, ∑ j, ‖M⁻¹ i j‖ * p j

theorem norm_inverse_mulVec_le [Nonempty ι] (M : Matrix ι ι ℂ) {z : ι → ℂ} {p : ι → ℝ}
    (hz : ∀ i, ‖z i‖ ≤ p i) : ‖M⁻¹ *ᵥ z‖ ≤ inverseRowBound M p := by
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  calc
    _ ≤ ∑ j, ‖M⁻¹ i j * z j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖M⁻¹ i j‖ * p j := Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hz j) (norm_nonneg _)
    _ ≤ inverseRowBound M p := le_ciSup
      (Set.finite_range (fun a => ∑ j, ‖M⁻¹ a j‖ * p j)).bddAbove i

omit [DecidableEq ι] in
/-- Strict centering of the intended lift is equivalent to the normalized bound. -/
theorem decrypt_eq_iff_normalized (B : Basis ι ℤ A) (hq : Odd q)
    {s : A} {c : A × A} {y : A} (hy : (q : A) ∣ phase s c - y) :
    decrypt B q s c = y ↔ ‖fun i => (B.repr y i : ℂ) / q‖ < 1 / 2 := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  rw [decrypt, basisCenter_eq_iff_norm_lt B hq hy, pi_norm_lt_iff (by positivity),
    pi_norm_lt_iff (by norm_num)]
  apply forall_congr'
  intro i
  rw [Basis.equivFun_apply, Int.norm_eq_abs, norm_div, Complex.norm_intCast,
    Complex.norm_natCast, div_lt_iff₀ hq', div_mul_eq_mul_div, one_mul]

/-- Any pair of exact upper bounds for the inverse evaluations can be used here.
The strict first test recovers the intended lift. The second test controls the
normalized coordinates in the second integral basis. -/
theorem entryPhase_of_bounds (B C : Basis ι ℤ A) (hq : Odd q)
    {s : A} {c : A × A} {y : A} (hy : (q : A) ∣ phase s c - y)
    {M S : Matrix ι ι ℂ} (he : M = S * (C.toMatrix B).map (algebraMap ℤ ℂ))
    (hM : IsUnit M.det) {z e : ι → ℂ}
    (hlift : (fun i => (B.repr y i : ℂ) / q) = M⁻¹ *ᵥ z + e)
    {U V : ℝ} (hU : ‖M⁻¹ *ᵥ z‖ ≤ U) (hV : ‖S⁻¹ *ᵥ z‖ ≤ V)
    (hm : U + ‖e‖ < 1 / 2) :
    let v := decrypt B q s c
    let R := C.toMatrix B
    v = y ∧
      (V + ‖R.map (algebraMap ℤ ℂ) *ᵥ e‖ ≤ 1 / 8 →
        ‖normalizedPhase R q (B.repr v)‖ ≤ 1 / 8) := by
  intro v R
  have hv : v = y := by
    apply (decrypt_eq_iff_normalized B hq hy).mpr
    rw [hlift]
    exact (norm_add_le _ _).trans_lt ((add_le_add_left hU _).trans_lt hm)
  refine ⟨hv, fun hs => ?_⟩
  have hx : (fun i => (normalizedPhase R q (B.repr v) i : ℂ)) =
      S⁻¹ *ᵥ z + R.map (algebraMap ℤ ℂ) *ᵥ e := by
    rw [normalizedPhase_complex, hv, hlift, mulVec_add, mulVec_mulVec]
    unfold R
    rw [change_mul_inverse he hM]
  have hb : ‖fun i => (normalizedPhase R q (B.repr v) i : ℂ)‖ ≤ 1 / 8 := by
    rw [hx]
    exact (norm_add_le _ _).trans ((add_le_add_left hV _).trans hs)
  rw [pi_norm_le_iff_of_nonneg (by norm_num)] at hb ⊢
  simpa only [Complex.norm_real] using hb

end RSFBase.HomomorphicEncryption
