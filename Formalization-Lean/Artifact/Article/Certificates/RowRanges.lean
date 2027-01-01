import Artifact.Article.Certificates.RowCheck

/-! # Finite checks for the Schur row bound

The inexpensive correlation test applies unless two different indices
sum to m−1. The remaining triples are enumerated by their unique such
pair and a third index. Splitting the ranges keeps kernel memory bounded.
-/

namespace RSF.RowCheck

abbrev Nodes := ℕ → GaussianInt

def table (xs : List GaussianInt) : Nodes := fun i => xs[i]?.getD 0

def symm (z : Nodes) (i j : ℕ) : GaussianInt := gram (z i) (z j)

def herm (z : Nodes) (i j : ℕ) : GaussianInt := gram (z i) (star (z j))

def checkRoots (m : ℕ) (z : Nodes) : Bool :=
  (List.range m).all fun j =>
    decide (nodeOK m (z j)) && (List.range j).all fun i => decide (apart (z i) (z j))

def diagonalOK (d : GaussianInt) : Prop := 40 * (B : ℤ) ≤ d.re ∧ d.im = 0

def small (a b x : GaussianInt) : Prop := 1000^2 * x.norm ≤ 331^2 * (a.re * b.re)

instance (d : GaussianInt) : Decidable (diagonalOK d) := by unfold diagonalOK; infer_instance
instance (a b x : GaussianInt) : Decidable (small a b x) := by unfold small; infer_instance

def pairOK (m : ℕ) (z : Nodes) (i j : ℕ) : Prop :=
  let a := herm z i i
  let b := herm z j j
  entryOK (z i) (z j) ∧ entryOK (z i) (star (z j)) ∧
    (i ≠ j → small a b (herm z i j)) ∧
    (i = j ∨ i + j + 1 ≠ m → small a b (symm z i j))

instance (m : ℕ) (z : Nodes) (i j : ℕ) : Decidable (pairOK m z i j) := by
  unfold pairOK
  dsimp only
  infer_instance

def checkPairs (m : ℕ) (z : Nodes) (is : List ℕ) : Bool :=
  is.all fun i => decide (diagonalOK (herm z i i)) &&
    (List.range m).all fun j => decide (pairOK m z i j)

def tripleOK (z : Nodes) (i j k : ℕ) : Prop :=
  detOK (det3 (symm z) i j k) (det3 (herm z) i j k)

instance (z : Nodes) (i j k : ℕ) : Decidable (tripleOK z i j k) := by
  unfold tripleOK
  infer_instance

def checkThird (z : Nodes) (a b t : ℕ) : Bool :=
  if t < a then decide (tripleOK z t a b)
  else if b < t then decide (tripleOK z a b t)
  else if a < t ∧ t < b then decide (tripleOK z a t b)
  else true

def checkSpecial (m : ℕ) (z : Nodes) (is : List ℕ) : Bool :=
  is.all fun a => (List.range m).all (checkThird z a (m - 1 - a))

theorem pairs_append {m : ℕ} {z : Nodes} {a b : List ℕ}
    (ha : checkPairs m z a = true) (hb : checkPairs m z b = true) :
    checkPairs m z (a ++ b) = true := by
  rw [checkPairs, List.all_append, ← checkPairs, ← checkPairs, ha, hb]
  rfl

theorem special_append {m : ℕ} {z : Nodes} {a b : List ℕ}
    (ha : checkSpecial m z a = true) (hb : checkSpecial m z b = true) :
    checkSpecial m z (a ++ b) = true := by
  rw [checkSpecial, List.all_append, ← checkSpecial, ← checkSpecial, ha, hb]
  rfl

end RSF.RowCheck
