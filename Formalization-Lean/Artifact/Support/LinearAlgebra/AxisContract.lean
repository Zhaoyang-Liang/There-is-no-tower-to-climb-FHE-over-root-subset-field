import Artifact.Support.LinearAlgebra.AxisMinor
import Artifact.Support.LinearAlgebra.SignedCompound
import Mathlib.Tactic.Ring

/-! # The linear coefficient of a perturbed three-row determinant -/

noncomputable section
namespace RSFBase
open Set Matrix Polynomial

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Restricted rows of A in the first position and of the identity in the other two. -/
def contractRows (A : Matrix (Fin m) (Fin m) R) (J : powersetCard (Fin m) 3)
    (u v w : Fin m) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![fun c => A u (frequencyTuple J c), axisUnitRow J v, axisUnitRow J w]

private theorem coeff_mul_linear (p q : R[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private theorem coeff_mul_constant (p q : R[X]) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [coeff_mul]
  simp

private theorem coeff_perturb_zero (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    ((1 + (X : R[X]) • A.map C) i j).coeff 0 = (1 : Matrix (Fin m) (Fin m) R) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem coeff_perturb_one (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    ((1 + (X : R[X]) • A.map C) i j).coeff 1 = A i j := by
  by_cases h : i = j <;> simp [h, coeff_one]

private theorem triple_val_two {α : Type*} (x y z : α) : ![x,y,z] 2 = z := rfl

/-- The three cyclic terms have positive signs, since a three-cycle is even. -/
theorem coeff_det_three_perturb (A : Matrix (Fin m) (Fin m) R)
    (J : powersetCard (Fin m) 3) (u v w : Fin m) :
    (((1 + (X : R[X]) • A.map C).submatrix ![u,v,w] (frequencyTuple J)).det.coeff 1) =
      (contractRows A J u v w).det + (contractRows A J v w u).det +
        (contractRows A J w u v).det := by
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, contractRows, Matrix.of_apply,
    coeff_sub, coeff_add, coeff_mul_linear, coeff_mul_constant, coeff_perturb_zero,
    coeff_perturb_one, triple_val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    axisUnitRow, frequencyTuple]
  ring

/-- The single-axis contraction of an identity minor inserts the new first row. -/
theorem contractRows_det (A : Matrix (Fin m) (Fin m) R)
    (J : powersetCard (Fin m) 3) (u v w : Fin m) :
    (∑ t, A u t * ((1 : Matrix (Fin m) (Fin m) R).submatrix ![t,v,w]
      (frequencyTuple J)).det) = (contractRows A J u v w).det := by
  let M := contractRows A J u v w
  let H : powersetCard (Fin m) 0 := ⟨∅, rfl⟩
  have h := det_eq_axisUnitRow_sum M 0 J H (A u) (fun _ => rfl)
    (fun j hj => False.elim (Finset.notMem_empty j hj))
  have hs : H.valᶜ = Finset.univ := by simp [H]
  rw [Finset.sum_coe_sort H.valᶜ (fun j => A u j * (M.updateRow 0 (axisUnitRow J j)).det),
    hs] at h
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h
  have he : (1 : Matrix (Fin m) (Fin m) R).submatrix ![t,v,w] (frequencyTuple J) =
      M.updateRow 0 (axisUnitRow J t) := by
    ext r c
    fin_cases r <;> rfl
  rw [he]

/-- Act on the first axis of the signed extension of a three-index array. -/
def contractAxis (A : Matrix (Fin m) (Fin m) R) (d : powersetCard (Fin m) 3 → R)
    (u v w : Fin m) : R :=
  ∑ t, A u t * signedFrequencyExtension d ![t,v,w]

theorem contractAxis_eq_minor_sum (A : Matrix (Fin m) (Fin m) R)
    (d : powersetCard (Fin m) 3 → R) (u v w : Fin m) :
    contractAxis A d u v w = ∑ J, (contractRows A J u v w).det * d J := by
  unfold contractAxis
  simp_rw [signedFrequencyExtension_eq_minor_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← contractRows_det, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- The three cyclic readings of one contracted array give the signed extension
of the third additive compound. The indices may coincide. -/
theorem signedFrequencyExtension_additiveCompound_three (A : Matrix (Fin m) (Fin m) R)
    (d : powersetCard (Fin m) 3 → R) (u v w : Fin m) :
    signedFrequencyExtension ((additiveCompound 3 A) *ᵥ d) ![u,v,w] =
      contractAxis A d u v w + contractAxis A d v w u + contractAxis A d w u v := by
  rw [signedFrequencyExtension_additiveCompound]
  simp only [coeff_det_three_perturb, add_mul, Finset.sum_add_distrib, contractAxis_eq_minor_sum]

end RSFBase
