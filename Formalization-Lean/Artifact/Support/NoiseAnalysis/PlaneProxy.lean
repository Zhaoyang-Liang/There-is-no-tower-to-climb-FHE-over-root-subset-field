import Artifact.Support.NoiseAnalysis.Subgaussian
import Artifact.Support.LinearAlgebra.PlaneForm
import Artifact.Support.LinearAlgebra.RealRowOperator

/-! # The two-dimensional proxy for a complex output of real sources -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open Matrix ProbabilityTheory MeasureTheory
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}

def planarRows (a : I → ℂ) : Matrix (Fin 2) I ℝ :=
  Matrix.of ![(fun i => (a i).re), (fun i => (a i).im)]

def planeProxy (a : I → ℂ) (S : Matrix I I ℝ) : PlaneForm :=
  let A := planarRows a
  ⟨quad S (A 0), A 0 ⬝ᵥ S *ᵥ (A 1), quad S (A 1)⟩

theorem planeProxy_mat (a : I → ℂ) {S : Matrix I I ℝ} (hs : S.PosSemidef) :
    (planeProxy a S).mat = planarRows a * S * (planarRows a)ᵀ := by
  let A := planarRows a
  have hm := (hs.mul_mul_conjTranspose_same A).isHermitian
  rw [conjTranspose_eq_transpose_of_trivial] at hm
  have hij (i j) : (A * S * Aᵀ) i j = A i ⬝ᵥ S *ᵥ (A j) := by
    rw [Matrix.mul_assoc]
    rfl
  have h10 : (A * S * Aᵀ) 1 0 = (A * S * Aᵀ) 0 1 := by
    simpa using hm.apply 0 1
  change _ = A * S * Aᵀ
  ext i j
  fin_cases i <;> fin_cases j
  · exact (hij 0 0).symm
  · exact (hij 0 1).symm
  · exact (hij 0 1).symm.trans h10.symm
  · exact (hij 1 1).symm

theorem planeProxy_eval (a : I → ℂ) {S : Matrix I I ℝ} (hs : S.PosSemidef) (x y : ℝ) :
    (planeProxy a S).eval x y = quad S (x • (planarRows a 0) + y • (planarRows a 1)) := by
  let A := planarRows a
  have hv : Aᵀ *ᵥ ![x,y] = x • (A 0) + y • (A 1) := by
    funext i
    simp [mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]
  rw [PlaneForm.eval_eq, planeProxy_mat a hs, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, hv, quad]

theorem planeProxy_nonneg (a : I → ℂ) {S : Matrix I I ℝ} (hs : S.PosSemidef) (x y : ℝ) :
    0 ≤ (planeProxy a S).eval x y := by rw [planeProxy_eval a hs]; exact quad_nonneg hs _

theorem SubgaussianRows.plane {X : Ω → I → ℝ} {S : Matrix I I ℝ}
    (h : SubgaussianRows μ X S) (hs : S.PosSemidef) (a : I → ℂ) (x y : ℝ) :
    HasSubgaussianMGF (fun ω => x * (project a (X ω)).re + y * (project a (X ω)).im)
      ((planeProxy a S).eval x y).toNNReal μ := by
  rw [planeProxy_eval a hs]
  simp_rw [project_re, project_im]
  simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using!
    h (x • (planarRows a 0) + y • (planarRows a 1))

end RSFBase.NoiseAnalysis
