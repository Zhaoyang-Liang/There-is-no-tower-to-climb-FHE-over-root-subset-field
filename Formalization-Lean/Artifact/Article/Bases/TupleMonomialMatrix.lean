import Artifact.Article.Bases.IntegralEvaluation

/-! # Monomial evaluation on ordered tuples, allowing repeated labels -/

noncomputable section
namespace RSF

open RSFBase Set

variable {m k : ℕ}

/-- Evaluate every monomial orbit sum at every ordered tuple of labels. -/
def tupleMonomialMatrix (h : k ≤ m) (v : Fin m → ℂ) :
    Matrix (Fin k → Fin m) (powersetCard (Fin m) k) ℂ :=
  Matrix.of fun I J =>
    monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) (v ∘ I)

/-- Restricting the ordered rows to increasing tuples recovers the original matrix. -/
theorem tupleMonomialMatrix_increasing (h : k ≤ m) (v : Fin m → ℂ) :
    (tupleMonomialMatrix h v).submatrix
      (fun T => (powersetCard.ofFinEmbEquiv.symm T : Fin k → Fin m)) id =
      monomialMatrix h v := rfl

end RSF
