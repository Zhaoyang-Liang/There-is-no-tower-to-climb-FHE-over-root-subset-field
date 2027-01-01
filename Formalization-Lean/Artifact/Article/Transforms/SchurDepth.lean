import Artifact.Article.Transforms.NewtonTriples
import Artifact.Article.Transforms.SchurWitness
import Artifact.Support.LinearAlgebra.CompoundDepth

/-! # Exact local depth of Schur evaluation on complex coordinates -/

noncomputable section
open Matrix RSFBase Set

namespace RSF

variable {m r : ℕ}

/-- Compose any program with the third compound using Newton's three layers. -/
theorem compound_three_program (A : Matrix (Fin m) (Fin m) ℂ)
    {D : Matrix (powersetCard (Fin m) 3) (powersetCard (Fin m) 3) ℂ}
    (p : ComplexLocalProgram replacementDistance r D) :
    ComplexLocalProgram replacementDistance (r + 3) (compound 3 A * D) := by
  let P := fun j : ℕ => additiveCompound 3 (A ^ j)
  have step (j : ℕ) {s : ℕ} {M : Matrix (powersetCard (Fin m) 3) (powersetCard (Fin m) 3) ℂ}
      (q : ComplexLocalProgram replacementDistance s M) :
      ComplexLocalProgram replacementDistance (s + 1) (P j * M) :=
    .step (P j) trivial (additiveCompound_radius_one _ _) q
  have hn : compound 3 A =
      (6 : ℂ)⁻¹ • (P 1 ^ 3 - (3 : ℂ) • (P 1 * P 2) + (2 : ℂ) • P 3) := (newton_triples A).1
  rw [hn, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
    pow_succ' (P 1) 2, pow_two (P 1), sub_eq_add_neg, ← neg_smul]
  simp only [Matrix.mul_assoc]
  exact ComplexLocalProgram.smul _ (.add
    (.add (step 1 (step 1 (step 1 p)))
      (ComplexLocalProgram.smul _ ((step 1 (step 2 p)).mono (by omega))))
    (ComplexLocalProgram.smul _ ((step 3 p).mono (by omega))))

/-- Diagonal row scaling before or after the compound adds no layer. -/
theorem schurMatrix_program (h : 3 ≤ m) {v : Fin m → ℂ} (hv : Function.Injective v) :
    ComplexLocalProgram replacementDistance 3 (schurMatrix h v) ∧
    ComplexLocalProgram replacementDistance 3 (schurMatrix h v)⁻¹ := by
  constructor
  · rw [schurMatrix_eq h (c := 1) one_ne_zero hv, rowFactors, inv_diagonal]
    apply MatrixProgram.diag _ trivial
    simpa only [Matrix.mul_one] using
      compound_three_program ((1 : ℂ) • vandermonde v) (r := 0) .input
  · rw [schurMatrix_inv h (c := 1) one_ne_zero hv, rowFactors]
    apply compound_three_program (r := 0)
    rw [← Matrix.mul_one (Matrix.diagonal _)]
    exact .diag _ trivial .input

/-- For distinct nonzero nodes the forward and inverse transforms each have
minimum depth three, with fixed positions and unrestricted complex weights. -/
theorem schurMatrix_depth_iff (hm : 6 ≤ m) {v : Fin m → ℂ}
    (hv : Function.Injective v) (hn : ∀ i, v i ≠ 0) (r : ℕ) :
    let S := schurMatrix (show 3 ≤ m by omega) v
    (ComplexLocalProgram replacementDistance r S ↔ 3 ≤ r) ∧
    (ComplexLocalProgram replacementDistance r S⁻¹ ↔ 3 ≤ r) := by
  have h : 3 ≤ m := by omega
  obtain ⟨T, I, hd, hf, hi⟩ := exists_disjoint_schurMatrix_ne_zero hm (by decide) h hv hn
  obtain ⟨pf, pi⟩ := schurMatrix_program h hv
  exact ⟨⟨fun p => ComplexLocalProgram.le_of_disjoint p hd hf, pf.mono⟩,
    ⟨fun p => ComplexLocalProgram.le_of_disjoint p hd.symm hi, pi.mono⟩⟩

/-- C1 for the trinomial of the paper. -/
theorem trinomial_schurMatrix_depth_iff (hm : 6 ≤ m) {v : Fin m → ℂ}
    (hv : Function.Injective v) (hroot : ∀ i, v i ^ m - v i + 2 = 0) (r : ℕ) :
    let S := schurMatrix (show 3 ≤ m by omega) v
    (ComplexLocalProgram replacementDistance r S ↔ 3 ≤ r) ∧
    (ComplexLocalProgram replacementDistance r S⁻¹ ↔ 3 ≤ r) := by
  apply schurMatrix_depth_iff hm hv _ r
  intro i h
  have he := hroot i
  rw [h, zero_pow (by omega : m ≠ 0), sub_zero, zero_add] at he
  norm_num at he

end RSF
