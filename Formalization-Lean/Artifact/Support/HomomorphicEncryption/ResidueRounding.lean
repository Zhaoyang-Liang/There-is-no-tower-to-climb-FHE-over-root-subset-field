import Artifact.Support.HomomorphicEncryption.ProjectedRounding
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

/-!
# Rounding by an auxiliary residue

For Q = ℓL the single residue of U replaces the two-term projection test.
For Q = nd, an invertible integral change of basis recovers the relevant
centered remainder from transformed residues modulo d alone.
-/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module Matrix
variable {n L Q D d ℓ : ℕ} {z A U X Y : ℤ} {B : ℝ}

/-- Nonnegative residue of the scaled coefficient. -/
def scaledResidue (n Q : ℕ) (U : ℤ) : ℤ := ((n : ℤ) * U) % (Q : ℤ)

theorem halfIntegerDist_scaled (hQ : 0 < Q) (n : ℕ) (U : ℤ) :
    halfIntegerDist ((n : ℝ) * U / Q) = |2 * (scaledResidue n Q U : ℝ) - Q| / (2 * Q) := by
  simpa only [Int.cast_mul, Int.cast_natCast, scaledResidue] using
    halfIntegerDist_div_natCast ((n : ℤ) * U) hQ

/-- The direct term is absorbed into U when the auxiliary modulus is ℓL. -/
theorem scaledResidue_projection_modEq (hL : 0 < L) (hD : 0 < D) (hQ : 0 < Q) (he : Q = ℓ * L)
    (hA : A ≡ X [ZMOD (D : ℤ)]) (hU : U ≡ ℓ * z + Y [ZMOD (Q : ℤ)])
    (hb : |(Y : ℝ) - (Q : ℝ) * X / D| ≤ B / 2)
    (hsep : (n : ℝ) * B < |2 * (scaledResidue n Q U : ℝ) - Q|) :
    roundTiesToEven ((n : ℝ) * U / Q) ≡
      roundTiesToEven (jointArg n L D z A) [ZMOD (n : ℤ)] := by
  have hV : U - ℓ * z ≡ Y [ZMOD (Q : ℤ)] := by
    simpa only [add_sub_cancel_left] using hU.sub (Int.ModEq.refl ((ℓ : ℤ) * z))
  have hu : jointArg n L Q z (U - ℓ * z) = (n : ℝ) * U / Q := by
    have hreal : (Q : ℝ) = ℓ * (L : ℝ) := by exact_mod_cast he
    simp only [jointArg, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
    rw [hreal]
    ring
  obtain ⟨k, hk⟩ := jointArg_projection_difference hD hQ hA hV n L z
  rw [hu] at hk
  apply roundTiesToEven_modEq_of_lt_halfIntegerDist (k := k)
  rw [Int.cast_natCast, hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n / (Q : ℝ)),
    halfIntegerDist_scaled hQ]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ n / (Q : ℝ))).trans_lt ?_
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ = (n : ℝ) * B := by field_simp
    _ < _ := hsep

/-- If Q = nd is odd, rounding nU/Q removes the centered residue modulo d. -/
theorem scaled_sub_bdiv (hn : 0 < n) (hd : Odd d) (U : ℤ) :
    (n : ℝ) * U / ((n * d : ℕ) : ℝ) - (U.bdiv d : ℝ) = (centered d U : ℝ) / d := by
  have hdp := hd.pos
  have h : (centered d U : ℝ) = U - d * (U.bdiv d : ℝ) := by
    rw [centered, Int.bmod_eq_self_sub_mul_bdiv, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [h, Nat.cast_mul]
  field_simp

theorem round_scaled_eq_bdiv (hn : 0 < n) (hd : Odd d) (U : ℤ) :
    roundTiesToEven ((n : ℝ) * U / ((n * d : ℕ) : ℝ)) = U.bdiv d := by
  apply roundTiesToEven_eq_of_lt_half
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hc : 2 * |(centered d U : ℝ)| < d := by
    exact_mod_cast (show 2 * |centered d U| < (d : ℤ) from centered_bound hd U)
  rw [scaled_sub_bdiv hn hd, abs_div, abs_of_pos hd', div_lt_iff₀ hd']
  linarith

theorem halfIntegerDist_scaled_mul (hn : 0 < n) (hd : Odd d) (U : ℤ) :
    halfIntegerDist ((n : ℝ) * U / ((n * d : ℕ) : ℝ)) =
      1 / 2 - |(centered d U : ℝ)| / d := by
  have h := abs_sub_roundTiesToEven_add_halfIntegerDist ((n : ℝ) * U / ((n * d : ℕ) : ℝ))
  rw [round_scaled_eq_bdiv hn hd, scaled_sub_bdiv hn hd, abs_div,
    abs_of_pos (Nat.cast_pos.mpr hd.pos : (0 : ℝ) < d)] at h
  exact eq_sub_of_add_eq' h

theorem scaledResidue_test_iff (hn : 0 < n) (hd : Odd d) (U : ℤ) (B : ℝ) :
    (n : ℝ) * B < |2 * (scaledResidue n (n * d) U : ℝ) - ((n * d : ℕ) : ℝ)| ↔
      2 * |(centered d U : ℝ)| + B < d := by
  have h := halfIntegerDist_scaled (Nat.mul_pos hn hd.pos) n U
  rw [halfIntegerDist_scaled_mul hn hd] at h
  have hdp := hd.pos
  rw [← div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * ((n * d : ℕ) : ℝ)), ← h,
    Nat.cast_mul, show (n : ℝ) * B / (2 * (n * (d : ℝ))) = B / (2 * d) by field_simp]
  rw [lt_sub_iff_add_lt]
  field_simp
  constructor <;> intro h' <;> linarith

variable {ι κ R : Type*} [CommRing R]

section Basis
variable [Fintype ι] (b : Basis ι ℤ R)

/-- The ring test for an arbitrary representative of the accumulated residue U. -/
theorem jointRounded_eq_of_scaledResidue {z A U X Y : R}
    (hL : 0 < L) (hD : 0 < D) (hQ : 0 < Q) (he : Q = ℓ * L)
    (hA : (D : R) ∣ A - X) (hU : (Q : R) ∣ U - ((ℓ : R) * z + Y))
    (hb : ∀ i, |(b.repr Y i : ℝ) - (Q : ℝ) * b.repr X i / D| ≤ B / 2)
    (hsep : ∀ i, (n : ℝ) * B < |2 * (scaledResidue n Q (b.repr U i) : ℝ) - Q|) :
    jointRounded b n L D z A = basisCenter b n (projectRow b n Q U) := by
  apply b.ext_elem
  intro i
  rw [repr_jointRounded, repr_basisCenter, repr_projectRow]
  have hu := repr_modEq_of_dvd b hU i
  rw [show (ℓ : R) = ((ℓ : ℤ) : R) by simp, ← zsmul_eq_mul, map_add, Finsupp.add_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul] at hu
  have hc := scaledResidue_projection_modEq hL hD hQ he (repr_modEq_of_dvd b hA i)
    hu (hb i) (hsep i)
  exact (Int.emod_bmod _ _).symm.trans
    ((congrArg (fun a => Int.bmod a n) hc.symm).trans (Int.emod_bmod _ _))

/-- Scaled projection plus the direct term reduced modulo Q. -/
def mergedResidue [Fintype κ] (ℓ Q D : ℕ) (d E : κ → R) (z : R) : R :=
  basisCenter b Q ((ℓ : R) * z + rowSum d (projectRow b Q D ∘ E))

theorem jointRounded_mergedResidue [Fintype κ] (hL : 0 < L) (hD : 0 < D)
    (hQ : 0 < Q) (he : Q = ℓ * L) (d E : κ → R) (z : R)
    (hb : ∀ i, |rowProjectionDifference b Q D d E i| ≤ B / 2)
    (hsep : ∀ i, (n : ℝ) * B <
      |2 * (scaledResidue n Q (b.repr (mergedResidue b ℓ Q D d E z) i) : ℝ) - Q|) :
    jointRounded b n L D z (basisCenter b D (rowSum d E)) =
      basisCenter b n (projectRow b n Q (mergedResidue b ℓ Q D d E z)) := by
  apply jointRounded_eq_of_scaledResidue b hL hD hQ he (dvd_basisCenter_sub b D _)
    (dvd_basisCenter_sub b Q _) _ hsep
  intro i
  rw [← rowProjectionDifference_eq]
  exact hb i

end Basis

section Matrix
variable [Fintype ι]

/-- Integral matrices preserve componentwise congruence. -/
theorem mulVec_modEq (M : Matrix ι ι ℤ) {u v : ι → ℤ}
    (h : ∀ i, u i ≡ v i [ZMOD (d : ℤ)]) (i : ι) :
    (M *ᵥ u) i ≡ (M *ᵥ v) i [ZMOD (d : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·)
    ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (h j))

variable [DecidableEq ι]

/-- Recover a centered vector from the transformed residues modulo d. -/
def recoverRemainder (M : Matrix ι ι ℤ) (d : ℕ) (Z : ι → ℤ) : ι → ℤ :=
  fun i => centered d ((M⁻¹ *ᵥ (fun j => Z j % d)) i)

theorem recoverRemainder_mulVec {M : Matrix ι ι ℤ} (hM : IsUnit M)
    (d : ℕ) (u : ι → ℤ) (i : ι) :
    recoverRemainder M d (M *ᵥ u) i = centered d (u i) := by
  have h (j : ι) : (M *ᵥ u) j % d ≡ (M *ᵥ u) j [ZMOD (d : ℤ)] := Int.emod_emod _ _
  have hc := mulVec_modEq M⁻¹ h i
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hM), one_mulVec] at hc
  exact (Int.emod_bmod _ _).symm.trans
    ((congrArg (fun a => Int.bmod a d) hc).trans (Int.emod_bmod _ _))

theorem transformed_residue_test_iff {M : Matrix ι ι ℤ} (hM : IsUnit M)
    (hn : 0 < n) (hd : Odd d) (u : ι → ℤ) (B : ℝ) (i : ι) :
    (n : ℝ) * B < |2 * (scaledResidue n (n * d) (u i) : ℝ) - ((n * d : ℕ) : ℝ)| ↔
      2 * |(recoverRemainder M d (M *ᵥ u) i : ℝ)| + B < d := by
  rw [recoverRemainder_mulVec hM, scaledResidue_test_iff hn hd]

/-- Applying M after exact division agrees in Z/nZ with subtracting the
transformed centered residue and then multiplying by the inverse of d. -/
theorem transformed_residue_rounding {M : Matrix ι ι ℤ} (hM : IsUnit M)
    (hcop : Nat.Coprime n d) {u y : ι → ℤ}
    (hy : ∀ i, y i ≡ (u i).bdiv d [ZMOD (n : ℤ)]) (i : ι) :
    ((M *ᵥ y) i : ZMod n) = (d : ZMod n)⁻¹ *
      (((M *ᵥ u) i : ZMod n) - ((M *ᵥ recoverRemainder M d (M *ᵥ u)) i : ZMod n)) := by
  have he : u - recoverRemainder M d (M *ᵥ u) = (d : ℤ) • (fun j => (u j).bdiv d) := by
    funext j
    rw [Pi.sub_apply, recoverRemainder_mulVec hM, Pi.smul_apply, smul_eq_mul]
    exact (eq_sub_of_add_eq' (Int.bmod_add_bdiv (u j) d)).symm
  rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr (mulVec_modEq M hy i),
    ← Int.cast_sub, ← Pi.sub_apply, ← mulVec_sub, he, mulVec_smul, Pi.smul_apply,
    smul_eq_mul, Int.cast_mul, Int.cast_natCast, ← mul_assoc, mul_comm (_⁻¹),
    ZMod.coe_mul_inv_eq_one d hcop.symm, one_mul]

end Matrix

end RSFBase.HomomorphicEncryption
