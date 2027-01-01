import Artifact.Support.LinearAlgebra.Compound
import Mathlib.Algebra.Polynomial.Coeff

/-! # Additive compounds as coefficients of ordinary compounds -/

noncomputable section
namespace RSFBase
open Set Polynomial

variable {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]

/-- The generating matrix for the compounds of an identity perturbation. -/
def compoundPolynomial (k : ℕ) (A : Matrix I I R) :
    Matrix (powersetCard I k) (powersetCard I k) R[X] :=
  compound k (1 + (X : R[X]) • A.map C)

/-- The coefficient of t in the kth compound of the identity plus tA. -/
def additiveCompound (k : ℕ) (A : Matrix I I R) :
    Matrix (powersetCard I k) (powersetCard I k) R :=
  (compoundPolynomial k A).map (fun p => p.coeff 1)

theorem additiveCompound_entry (k : ℕ) (A : Matrix I I R) (s t : powersetCard I k) :
    additiveCompound k A s t = (compound k (1 + (X : R[X]) • A.map C) s t).coeff 1 := rfl

end RSFBase
