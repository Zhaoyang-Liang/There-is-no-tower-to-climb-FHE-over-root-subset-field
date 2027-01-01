import Artifact.Support.Analysis.RoundingStability
import Artifact.Support.NumberTheory.BalancedDigits

/-!
# Exact arithmetic of the projected rounding test

The letter D denotes the denominator of the accumulated component and Q
denotes the auxiliary modulus. All residues used in the distance formula
are nonnegative, even for negative input coefficients.
-/

noncomputable section
namespace RSFBase.HomomorphicEncryption

variable {n L Q D : ℕ} {z V A X Y : ℤ} {B : ℝ}

/-- The coefficient before joint rounding, with denominator D in the second term. -/
def jointArg (n L D : ℕ) (z A : ℤ) : ℝ :=
  (n : ℝ) * z / L + (n : ℝ) * A / D

/-- Least nonnegative residue of the projected numerator. -/
def projectionResidue (n L Q : ℕ) (z V : ℤ) : ℤ :=
  (n * ((Q : ℤ) * z + (L : ℤ) * V)) % ((L * Q : ℕ) : ℤ)

/-- Exact distance of the projected argument from a half-integer. -/
theorem halfIntegerDist_jointArg (hL : 0 < L) (hQ : 0 < Q) (n : ℕ) (z V : ℤ) :
    halfIntegerDist (jointArg n L Q z V) =
      |2 * (projectionResidue n L Q z V : ℝ) - L * Q| / (2 * L * Q) := by
  let t := n * ((Q : ℤ) * z + (L : ℤ) * V)
  have ht : jointArg n L Q z V = (t : ℝ) / ((L * Q : ℕ) : ℝ) := by
    simp only [jointArg, t, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_add]
    field_simp
  rw [ht, halfIntegerDist_div_natCast t (Nat.mul_pos hL hQ)]
  simp only [Nat.cast_mul, mul_assoc, t, projectionResidue]

/-- Reduction of either accumulated lift contributes only an integer multiple of n. -/
theorem jointArg_projection_difference (hD : 0 < D) (hQ : 0 < Q)
    (hA : A ≡ X [ZMOD (D : ℤ)]) (hV : V ≡ Y [ZMOD (Q : ℤ)]) (n L : ℕ) (z : ℤ) :
    ∃ k : ℤ, jointArg n L Q z V - (jointArg n L D z A + (n : ℝ) * k) =
      (n : ℝ) / Q * (Y - (Q : ℝ) * X / D) := by
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hA
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hV
  refine ⟨a - v, ?_⟩
  have ha' : (A : ℝ) = X - (D : ℝ) * a := by
    exact_mod_cast (show A = X - (D : ℤ) * a by omega)
  have hv' : (V : ℝ) = Y - (Q : ℝ) * v := by
    exact_mod_cast (show V = Y - (Q : ℤ) * v by omega)
  rw [jointArg, jointArg, ha', hv', Int.cast_sub]
  generalize (n : ℝ) * z / L = w
  field_simp
  ring

/-- The strict integer-residue test certifies agreement modulo n of the
two rounded coefficients. X and Y are the unreduced weighted sums. -/
theorem jointArg_projection_modEq (hL : 0 < L) (hD : 0 < D) (hQ : 0 < Q)
    (hA : A ≡ X [ZMOD (D : ℤ)]) (hV : V ≡ Y [ZMOD (Q : ℤ)])
    (hb : |(Y : ℝ) - (Q : ℝ) * X / D| ≤ B / 2)
    (hsep : (n : ℝ) * L * B < |2 * (projectionResidue n L Q z V : ℝ) - L * Q|) :
    roundTiesToEven (jointArg n L Q z V) ≡
      roundTiesToEven (jointArg n L D z A) [ZMOD (n : ℤ)] := by
  obtain ⟨k, hk⟩ := jointArg_projection_difference hD hQ hA hV n L z
  apply roundTiesToEven_modEq_of_lt_halfIntegerDist (k := k)
  rw [Int.cast_natCast, hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n / (Q : ℝ)),
    halfIntegerDist_jointArg hL hQ]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ n / (Q : ℝ))).trans_lt ?_
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ = (n : ℝ) * L * B := by field_simp
    _ < _ := hsep

open Module
variable {ι κ R : Type*} [CommRing R] (b : Basis ι ℤ R)

/-- Ring congruences descend to all integral basis coordinates. -/
theorem repr_modEq_of_dvd {a x : R} (h : (D : R) ∣ a - x) (i : ι) :
    b.repr a i ≡ b.repr x i [ZMOD (D : ℤ)] := by
  obtain ⟨y, hy⟩ := h
  rw [← Int.cast_natCast, ← zsmul_eq_mul] at hy
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  refine ⟨b.repr y i, ?_⟩
  simpa only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] using
    congrArg (fun u => b.repr u i) hy

variable [Finite ι]

/-- Round and center the two-term expression in each integral basis coordinate. -/
def jointRounded (n L D : ℕ) (z A : R) : R :=
  basisCenter b n (b.equivFun.symm fun i =>
    roundTiesToEven (jointArg n L D (b.repr z i) (b.repr A i)))

theorem repr_jointRounded (n L D : ℕ) (z A : R) (i : ι) :
    b.repr (jointRounded b n L D z A) i =
      centered n (roundTiesToEven (jointArg n L D (b.repr z i) (b.repr A i))) := by
  rw [jointRounded, repr_basisCenter, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- The projection test for arbitrary representatives A,V of the two weighted sums. -/
theorem jointRounded_eq_of_projection {z A V X Y : R}
    (hL : 0 < L) (hD : 0 < D) (hQ : 0 < Q) (hA : (D : R) ∣ A - X) (hV : (Q : R) ∣ V - Y)
    (hb : ∀ i, |(b.repr Y i : ℝ) - (Q : ℝ) * b.repr X i / D| ≤ B / 2)
    (hsep : ∀ i, (n : ℝ) * L * B <
      |2 * (projectionResidue n L Q (b.repr z i) (b.repr V i) : ℝ) - L * Q|) :
    jointRounded b n L Q z V = jointRounded b n L D z A := by
  apply b.ext_elem
  intro i
  rw [repr_jointRounded, repr_jointRounded]
  have he := jointArg_projection_modEq hL hD hQ (repr_modEq_of_dvd b hA i)
    (repr_modEq_of_dvd b hV i) (hb i) (hsep i)
  exact (Int.emod_bmod _ _).symm.trans
    ((congrArg (fun a => Int.bmod a n) he).trans (Int.emod_bmod _ _))

/-- Integer projection of a row, rounded in the given basis. -/
def projectRow (Q D : ℕ) (x : R) : R :=
  b.equivFun.symm fun i => roundTiesToEven ((Q : ℝ) * b.repr x i / D)

theorem repr_projectRow (Q D : ℕ) (x : R) (i : ι) :
    b.repr (projectRow b Q D x) i = roundTiesToEven ((Q : ℝ) * b.repr x i / D) := by
  rw [projectRow, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

variable [Fintype κ]

/-- An unreduced sum of rows with ring-valued weights. -/
def rowSum (d E : κ → R) : R := ∑ r, d r * E r

/-- Each row error is multiplied by its weight in the ring. This coordinate
formula uses all input coordinates, including the off-diagonal terms. -/
def rowProjectionDifference [Fintype ι] (Q D : ℕ) (d E : κ → R) (i : ι) : ℝ :=
  ∑ r, ∑ j, (b.repr (d r * b j) i : ℝ) *
    ((roundTiesToEven ((Q : ℝ) * b.repr (E r) j / D) : ℝ) -
      (Q : ℝ) * b.repr (E r) j / D)

omit [Finite ι] in
theorem repr_rowSum [Fintype ι] (d E : κ → R) (i : ι) :
    (b.repr (rowSum d E) i : ℝ) =
      ∑ r, ∑ j, (b.repr (d r * b j) i : ℝ) * (b.repr (E r) j : ℝ) := by
  have hx (r : κ) : d r * E r = ∑ j, b.repr (E r) j • (d r * b j) := by
    conv_lhs => rw [← b.sum_repr (E r)]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
  simp only [rowSum, hx, map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_comm]

theorem rowProjectionDifference_eq [Fintype ι] (Q D : ℕ) (d E : κ → R) (i : ι) :
    rowProjectionDifference b Q D d E i =
      (b.repr (rowSum d (projectRow b Q D ∘ E)) i : ℝ) -
        (Q : ℝ) * b.repr (rowSum d E) i / D := by
  rw [repr_rowSum, repr_rowSum, rowProjectionDifference]
  simp only [Function.comp_apply, repr_projectRow, Finset.mul_sum, div_eq_mul_inv,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Project actual integer rows first, accumulate in the ring, and compare with
the exact result after final rounding and reduction. -/
theorem jointRounded_projectRows [Fintype ι] (hL : 0 < L) (hD : 0 < D) (hQ : 0 < Q)
    (d E : κ → R) (z : R)
    (hb : ∀ i, |rowProjectionDifference b Q D d E i| ≤ B / 2)
    (hsep : ∀ i, (n : ℝ) * L * B <
      |2 * (projectionResidue n L Q (b.repr z i)
        (b.repr (basisCenter b Q (rowSum d (projectRow b Q D ∘ E))) i) : ℝ) - L * Q|) :
    jointRounded b n L Q z (basisCenter b Q (rowSum d (projectRow b Q D ∘ E))) =
      jointRounded b n L D z (basisCenter b D (rowSum d E)) := by
  apply jointRounded_eq_of_projection b hL hD hQ (dvd_basisCenter_sub b D _)
    (dvd_basisCenter_sub b Q _) _ hsep
  intro i
  rw [← rowProjectionDifference_eq]
  exact hb i

end RSFBase.HomomorphicEncryption
