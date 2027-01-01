import Artifact.Support.HomomorphicEncryption.BalancedPhase
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Applying integral maps to digits before sharing rows -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Matrix Module

variable {R ι κ Λ : Type*} [CommRing R] [Fintype Λ] {ℓ : ℕ}
  (U : ι → Λ → R →ₗ[ℤ] R)

/-- Combine the contributions of all inputs to one map index. -/
def sharedInputs (x : Λ → R) (i : ι) : R := ∑ l, U i l (x l)

/-- Apply the maps after digit extraction, then share each row across inputs. -/
def sharedDigits (d : Λ → Fin ℓ → R) (i : ι) (j : Fin ℓ) : R :=
  ∑ l, U i l (d l j)

/-- Digit reconstruction commutes with all the integral maps and input sums. -/
theorem sharedDigits_reconstruct (G : ℕ) (d : Λ → Fin ℓ → R) (x : Λ → R)
    (hd : ∀ l, ∑ j, (G : R) ^ j.val * d l j = x l) (i : ι) :
    ∑ j, (G : R) ^ j.val * sharedDigits U d i j = sharedInputs U x i := by
  simp only [sharedDigits, sharedInputs, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hd l, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]

section Coordinates
variable [Fintype κ] [DecidableEq κ] (B S : Basis κ ℤ R) (d : Λ → Fin ℓ → R)

/-- The change-of-basis matrix applied to a shared multiplier gives the sum
of the transformed digit vectors in the second basis. -/
theorem sharedDigits_coordinates (i : ι) (j : Fin ℓ) :
    S.toMatrix B *ᵥ B.repr (sharedDigits U d i j) =
      ∑ l, (LinearMap.toMatrix S S (U i l)) *ᵥ (S.toMatrix B *ᵥ B.repr (d l j)) := by
  rw [Basis.toMatrix_mulVec_repr]
  simp only [Basis.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr, sharedDigits, map_sum]
  funext r
  rw [Finsupp.finsetSum_apply, Finset.sum_apply]

/-- Applying the inverse change of basis recovers the original integral coordinates. -/
theorem sharedDigits_inverse_coordinates (i : ι) (j : Fin ℓ) :
    (S.toMatrix B)⁻¹ *ᵥ
      (∑ l, (LinearMap.toMatrix S S (U i l)) *ᵥ (S.toMatrix B *ᵥ B.repr (d l j))) =
        B.repr (sharedDigits U d i j) := by
  have hinv : (S.toMatrix B)⁻¹ = B.toMatrix S :=
    Matrix.inv_eq_left_inv (Basis.toMatrix_mul_toMatrix_flip B S)
  rw [← sharedDigits_coordinates U B S d, hinv, Basis.toMatrix_mulVec_repr,
    Basis.toMatrix_mulVec_repr]

/-- The reconstructed vector may be formed either before or after applying
the maps. The inner coordinates are in B, the outer ones in S. -/
theorem sharedDigits_reconstruct_coordinates (G : ℕ) (i : ι) :
    (∑ l, (LinearMap.toMatrix S S (U i l)) *ᵥ
      (S.toMatrix B *ᵥ (∑ j, (G : ℤ) ^ j.val • (B.repr (d l j) : κ → ℤ)))) =
    ∑ j, (G : ℤ) ^ j.val • (S.toMatrix B *ᵥ B.repr (sharedDigits U d i j)) := by
  simp only [sharedDigits_coordinates U B S d, mulVec_sum, mulVec_smul, Finset.smul_sum]
  exact Finset.sum_comm

end Coordinates

section Rows
variable [Fintype ι]

/-- The shared pair is the sum of the pairs accumulated independently for each input. -/
theorem sharedDigits_weightedRows (d : Λ → Fin ℓ → R) (E : ι → Fin ℓ → R × R) :
    weightedRows (sharedDigits U d) E =
      ∑ l, weightedRows (fun i j => U i l (d l j)) E := by
  apply Prod.ext <;> simp only [weightedRows, sharedDigits, Finset.sum_mul,
    Prod.fst_sum, Prod.snd_sum]
  all_goals
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Each distinct row is counted once, with its full multiplier. -/
theorem sharedDigits_error (d : Λ → Fin ℓ → R) (e : ι → Fin ℓ → R) :
    (∑ l, digitError (fun i j => U i l (d l j)) e) =
      ∑ i, ∑ j, sharedDigits U d i j * e i j := by
  simp only [digitError, sharedDigits, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Rows

section Balanced
variable [Finite κ] (B : Basis κ ℤ R) {G L : ℕ}

/-- Use the balanced digits of the second components themselves. The exact sum
recovers the transformed centered representatives. -/
theorem sharedDigits_balanced (hL : Odd L) (hG : Odd G) (hG3 : 3 ≤ G)
    (x : Λ → R) (i : ι) :
    ∑ j, (G : R) ^ j.val * sharedDigits U (digitVector B G L ∘ x) i j =
      sharedInputs U (basisReduction B L ∘ x) i :=
  sharedDigits_reconstruct U _ _ _ (fun l => basisReduction_digit_sum B hL hG hG3 (x l)) i

/-- Changing representatives of the inputs preserves every shared moment modulo L. -/
theorem sharedInputs_dvd_sub (L : ℕ) (x y : Λ → R) (hxy : ∀ l, (L : R) ∣ x l - y l)
    (i : ι) : (L : R) ∣ sharedInputs U x i - sharedInputs U y i := by
  rw [sharedInputs, sharedInputs, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun l _ => ?_
  obtain ⟨z, hz⟩ := hxy l
  rw [← map_sub, hz, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  exact dvd_mul_right _ _

variable [Fintype ι]

/-- Actual weighted public rows, with one error contribution per distinct row.
The target may be written using the original representatives of the inputs. -/
theorem sharedDigits_accumulator (P Q G L : ℕ) (hQ : Odd Q) (hG : Odd G)
    (hG3 : 3 ≤ G) (hLQ : L ∣ Q) (s : R) (F : ι → R)
    (x : Λ → R) (a e : ι → Fin (Nat.clog G Q) → R) :
    let red := basisReduction B
    let D := sharedDigits U (digitVector B G L ∘ x)
    let a' := levelRows G hQ hLQ ∘ a
    let e' := levelRows G hQ hLQ ∘ e
    ((P * L : ℕ) : R) ∣ phase s (accumulator red P Q G L s F D a' e') -
      ((P : R) * target (sharedInputs U x) F + ∑ i, ∑ j, D i j * e' i j) := by
  intro red D a' e'
  let H := sharedInputs U (red L ∘ x)
  have hA := accumulator_dvd_sub red P Q G L hLQ s F H D a' e'
    (sharedDigits_balanced U B (hQ.of_dvd_nat hLQ) hG hG3 x)
  have ht : (L : R) ∣ target H F - target (sharedInputs U x) F := by
    rw [target, target, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left
      (sharedInputs_dvd_sub U L (red L ∘ x) x (fun l => red.dvd_sub L (x l)) i) _
  rw [← sub_add_sub_cancel _ ((P : R) * target H F + digitError D e')]
  refine dvd_add hA ?_
  rw [digitError, add_sub_add_right_eq_sub, ← mul_sub, Nat.cast_mul]
  exact mul_dvd_mul_left _ ht

end Balanced
end RSFBase.HomomorphicEncryption
