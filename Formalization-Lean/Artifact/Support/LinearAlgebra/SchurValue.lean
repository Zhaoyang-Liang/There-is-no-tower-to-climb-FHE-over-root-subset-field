import Artifact.Support.Combinatorics.Shifted
import Mathlib.LinearAlgebra.Vandermonde

/-! # Schur values given by alternants at pairwise distinct points -/

noncomputable section
namespace RSFBase
open Matrix

variable {k m : ℕ} {F : Type*} [Field F]

/-- The determinant ratio in the paper. Only used at pairwise distinct inputs. -/
def schurValue (a : RectTuple k m) (x : Fin k → F) : F :=
  (Matrix.of fun i j : Fin k => x i ^ ((a j).val + j.val)).det / (vandermonde x).det

end RSFBase
