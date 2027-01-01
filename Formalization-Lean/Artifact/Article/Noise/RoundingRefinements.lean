import Artifact.Support.HomomorphicEncryption.ProjectedRounding

/-! # Rounding refinements for the joint output formula -/

noncomputable section
namespace RSF
open Module RSFBase RSFBase.HomomorphicEncryption

variable {R ι κ : Type*} [CommRing R] {k : ℕ}

/-- Move the last digit into the preceding position and shorten the list. -/
def mergeTopDigits (G : R) (d : Fin (k + 2) → R) (j : Fin (k + 1)) : R :=
  d j.castSucc + if j = Fin.last k then G * d (Fin.last (k + 1)) else 0

/-- The change in a weighted sum depends only on the two highest rows. -/
theorem mergeTopDigits_difference (G : R) (d e : Fin (k + 2) → R) :
    (∑ j : Fin (k + 1), mergeTopDigits G d j * e j.castSucc) -
      (∑ j : Fin (k + 2), d j * e j) =
    d (Fin.last (k + 1)) * (G * e (Fin.last k).castSucc - e (Fin.last (k + 1))) := by
  rw [Fin.sum_univ_castSucc (fun j : Fin (k + 2) => d j * e j)]
  simp only [mergeTopDigits, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Merging preserves the exact value of the radix expansion. -/
theorem mergeTopDigits_value (G : R) (d : Fin (k + 2) → R) :
    (∑ j : Fin (k + 1), G ^ j.val * mergeTopDigits G d j) =
      ∑ j : Fin (k + 2), G ^ j.val * d j := by
  have h := mergeTopDigits_difference G d (fun j => G ^ j.val)
  simp only [Fin.val_castSucc, Fin.val_last, pow_succ', sub_self, mul_zero] at h
  simpa only [mul_comm] using sub_eq_zero.mp h

/-- After merging the two highest digits, the target part cancels and only
the two corresponding residual terms contribute to the difference. -/
theorem mergeTopDigits_contribution (P G F : R) (d e : Fin (k + 2) → R) :
    (∑ j : Fin (k + 1), mergeTopDigits G d j * (P * G ^ j.val * F + e j.castSucc)) -
      (∑ j : Fin (k + 2), d j * (P * G ^ j.val * F + e j)) =
    d (Fin.last (k + 1)) * (G * e (Fin.last k).castSucc - e (Fin.last (k + 1))) := by
  have h := mergeTopDigits_difference G d (fun j => P * G ^ j.val * F + e j)
  simp only [Fin.val_castSucc, Fin.val_last, pow_succ] at h
  rw [h]
  ring

variable {P p L L' n Q : ℕ}

/-- At L' = L and n = L/p, the two terms are rounded together using Pp. -/
theorem jointArg_combined (hL : L = n * p) (hn : 0 < n) (hp : 0 < p) (hP : 0 < P)
    (z A : ℤ) : jointArg n L (P * L) z A = ((P : ℝ) * z + A) / (P * (p : ℝ)) := by
  simp only [jointArg, hL, Nat.cast_mul]
  field_simp

/-- Specialize to the quotient of a modulus by a positive divisor. -/
theorem jointArg_divisor (hL : 0 < L) (hp : 0 < p) (hdiv : p ∣ L) (hP : 0 < P)
    (z A : ℤ) : jointArg (L / p) L (P * L) z A = ((P : ℝ) * z + A) / (P * (p : ℝ)) :=
  jointArg_combined (Nat.div_mul_cancel hdiv).symm
    (Nat.div_pos (Nat.le_of_dvd hL hdiv) hp) hp hP z A

/-- The combined formula applies to every coordinate of either component
and to a direct term of a linear map. -/
theorem jointRounded_combined [Finite ι] (b : Basis ι ℤ R) (hL : L = n * p)
    (hn : 0 < n) (hp : 0 < p) (hP : 0 < P) (z A : R) :
    jointRounded b n L (P * L) z A =
      basisCenter b n (b.equivFun.symm fun i =>
        roundTiesToEven (((P : ℝ) * b.repr z i + b.repr A i) / (P * (p : ℝ)))) := by
  simp only [jointRounded, jointArg_combined hL hn hp hP]

/-- The key projection criterion for denominator PL', applied separately
to each output component. The auxiliary modulus need not be a multiple of L. -/
theorem key_projection_rounding [Fintype ι] [Fintype κ] (b : Basis ι ℤ R)
    (hL : 0 < L) (hP : 0 < P) (hL' : 0 < L') (hQ : 0 < Q)
    (d E : κ → R) (z : R) {B : ℝ}
    (hb : ∀ i, |rowProjectionDifference b Q (P * L') d E i| ≤ B / 2)
    (hsep : ∀ i, (n : ℝ) * L * B <
      |2 * (projectionResidue n L Q (b.repr z i)
        (b.repr (basisCenter b Q (rowSum d (projectRow b Q (P * L') ∘ E))) i) : ℝ) - L * Q|) :
    jointRounded b n L Q z (basisCenter b Q (rowSum d (projectRow b Q (P * L') ∘ E))) =
      jointRounded b n L (P * L') z (basisCenter b (P * L') (rowSum d E)) :=
  jointRounded_projectRows b hL (Nat.mul_pos hP hL') hQ d E z hb hsep

end RSF
