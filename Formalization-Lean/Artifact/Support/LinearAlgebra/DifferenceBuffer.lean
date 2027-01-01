import Artifact.Support.LinearAlgebra.DifferenceLine
import Artifact.Support.LinearAlgebra.VandermondeCost
import Artifact.Support.Combinatorics.ChooseBounds

/-! # Bounded coefficient arrays for forward and reverse Vandermonde passes -/

noncomputable section
namespace RSFBase.DifferenceBuffer
open MvPolynomial Matrix

variable {k m : ℕ} {R : Type*} [CommRing R]

/-- A dense coefficient box with k axes of length m. -/
abbrev Box (k m : ℕ) (R : Type*) := (Fin k → Fin m) → R

def index (t : Fin k → Fin m) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (t i).val)

def pack (m : ℕ) (P : MvPolynomial (Fin k) R) : Box k m R :=
  fun t => coeff (index t) P

theorem pack_eq_coeffArray {T : Type*} (P : T → MvPolynomial (Fin k) R)
    (t : Fin k → Fin m) (x : T) : pack m (P x) t = coeffArray m P t x := rfl

/-- No cell outside the box is needed. -/
def read (A : Box k m R) (D : Fin k →₀ ℕ) : R :=
  if hb : ∀ i, D i < m then A (fun i => ⟨D i, hb i⟩) else 0

theorem read_pack (P : MvPolynomial (Fin k) R) (hp : ∀ i, degreeOf i P < m)
    (D : Fin k →₀ ℕ) : read (pack m P) D = coeff D P := by
  unfold read
  split
  · rename_i hb
    have he : index (fun i => (⟨D i, hb i⟩ : Fin m)) = D := Finsupp.ext fun _ => rfl
    rw [pack, he]
  · rename_i hb
    exact Eq.symm (by_contra fun hn => hb fun i =>
      (monomial_le_degreeOf i (mem_support_iff.mpr hn)).trans_lt (hp i))

/-- Read the previous exponent on one axis, with zero at the lower boundary. -/
def shifted (A : Box k m R) (D : Fin k →₀ ℕ) (i : Fin k) : R :=
  if i ∈ D.support then read A (D - Finsupp.single i 1) else 0

theorem shifted_pack (P : MvPolynomial (Fin k) R) (hp : ∀ i, degreeOf i P < m)
    (D : Fin k →₀ ℕ) (i : Fin k) : shifted (pack m P) D i = coeff D (X i * P) := by
  rw [shifted, coeff_X_mul', read_pack P hp]

/-- Each cell of the new box is the difference of two shifted reads. -/
def forward (p : Fin k × Fin k) (A : Box k m R) : Box k m R :=
  fun t => shifted A (index t) p.2 - shifted A (index t) p.1

/-- The reverse pass is the prefix sum on the appropriate diagonal. -/
def backward (p : Fin k × Fin k) (A : Box k m R) : Box k m R :=
  fun t =>
    let D := index t
    let d := D p.1 + D p.2
    ∑ j ∈ Finset.range (D p.1 + 1), read A (lineExponent D p.1 p.2 j (d+1-j))

theorem forward_pack (p : Fin k × Fin k) (P : MvPolynomial (Fin k) R)
    (hp : ∀ i, degreeOf i P < m) :
    forward p (pack m P) = pack m ((X p.2 - X p.1) * P) := by
  funext t
  rw [forward, shifted_pack P hp, shifted_pack P hp]
  rw [pack, sub_mul, coeff_sub]

theorem backward_pack (p : Fin k × Fin k) (hne : p.1 ≠ p.2)
    (P : MvPolynomial (Fin k) R) (hq : ∀ i, degreeOf i ((X p.2 - X p.1) * P) < m) :
    backward p (pack m ((X p.2 - X p.1) * P)) = pack m P := by
  funext t
  let D := index t
  let d := D p.1 + D p.2
  have hi : D p.1 ≤ d := Nat.le_add_right _ _
  have he := lineInput_eq_prefix P D d hne hi
  rw [lineInput_nat P D _ _ _ hi, show d - D p.1 = D p.2 by unfold d; omega,
    lineExponent_self] at he
  simp only [backward, read_pack _ hq]
  exact he.symm

/-- For a valid input the prefix sums need not be recomputed. Each entry
uses one input and at most one earlier output, just as in the addition bound. -/
theorem backward_recurrence (p : Fin k × Fin k) (hne : p.1 ≠ p.2)
    (P : MvPolynomial (Fin k) R) (hp : ∀ i, degreeOf i P < m)
    (hq : ∀ i, degreeOf i ((X p.2 - X p.1) * P) < m) (t : Fin k → Fin m) :
    let A := pack m ((X p.2 - X p.1) * P)
    let D := Finsupp.single p.2 1 + index t
    backward p A t = read A D + shifted (backward p A) D p.1 := by
  intro A D
  unfold A
  rw [backward_pack p hne P hq, read_pack _ hq, shifted_pack P hp, sub_mul, coeff_sub,
    sub_add_cancel]
  exact (coeff_X_mul _ _ P).symm

/-- The previous output, when present, has strictly smaller a-exponent. -/
theorem backward_precedes (p : Fin k × Fin k) (hne : p.1 ≠ p.2)
    (t : Fin k → Fin m) (ht : p.1 ∈ (Finsupp.single p.2 1 + index t).support) :
    (Finsupp.single p.2 1 + index t - Finsupp.single p.1 1 : Fin k →₀ ℕ) p.1 <
      index t p.1 := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add] at ht
  rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hne,
    Finsupp.single_eq_same, zero_add]
  omega

/-- The active array is read, the other array is overwritten, and the roles swap. -/
abbrev State (k m : ℕ) (R : Type*) := Box k m R × Box k m R

def forwardStep (p : Fin k × Fin k) (A : State k m R) : State k m R :=
  (forward p A.1, A.1)

def backwardStep (A : State k m R) (p : Fin k × Fin k) : State k m R :=
  (backward p A.1, A.1)

def partialProduct (P : MvPolynomial (Fin k) R) (s : Finset (Fin k × Fin k)) :=
  (∏ p ∈ s, (X p.2 - X p.1)) * P

variable (h : k ≤ m) (P : MvPolynomial (Fin k) R) (hp : ∀ i, degreeOf i P ≤ m-k)

include h hp

/-- Every intermediate polynomial is represented exactly by the same array size. -/
theorem partial_degree {s : Finset (Fin k × Fin k)} (hs : s ⊆ vandermondePairs k) (i : Fin k) :
    degreeOf i (partialProduct P s) < m :=
  (degreeOf_vandermonde_prod_mul_le h P hp hs i).trans_lt
    (Nat.sub_lt ((Fin.pos i).trans_le h) Nat.one_pos)

theorem read_partial {s : Finset (Fin k × Fin k)} (hs : s ⊆ vandermondePairs k)
    (D : Fin k →₀ ℕ) :
    read (pack m (partialProduct P s)) D = coeff D (partialProduct P s) :=
  read_pack _ (partial_degree h P hp hs) D

/-- A forward fold, processing the last factor first. The inactive array is arbitrary. -/
theorem forward_run (l : List (Fin k × Fin k)) (hn : l.Nodup)
    (hs : l.toFinset ⊆ vandermondePairs k) (tmp : Box k m R) :
    (l.foldr forwardStep (pack m P, tmp)).1 = pack m (partialProduct P l.toFinset) := by
  induction l with
  | nil => simp [partialProduct]
  | cons p l ih =>
    obtain ⟨hpl, hn'⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons] at hs ⊢
    have hs' := (Finset.insert_subset_iff.mp hs).2
    rw [List.foldr_cons, forwardStep]
    dsimp only
    rw [ih hn' hs', forward_pack p _ (partial_degree h P hp hs')]
    rw [partialProduct, partialProduct, Finset.prod_insert (by simpa using hpl), mul_assoc]

/-- Undo factors in the opposite order, keeping just the same pair of arrays. -/
theorem backward_run (l : List (Fin k × Fin k)) (hn : l.Nodup)
    (hs : l.toFinset ⊆ vandermondePairs k) (tmp : Box k m R) :
    (l.foldl backwardStep (pack m (partialProduct P l.toFinset), tmp)).1 = pack m P := by
  induction l generalizing tmp with
  | nil => simp [partialProduct]
  | cons p l ih =>
    obtain ⟨hpl, hn'⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons] at hs ⊢
    obtain ⟨hp', hs'⟩ := Finset.insert_subset_iff.mp hs
    have he : partialProduct P (insert p l.toFinset) =
        (X p.2 - X p.1) * partialProduct P l.toFinset := by
      rw [partialProduct, partialProduct, Finset.prod_insert (by simpa using hpl), mul_assoc]
    have hq := partial_degree h P hp hs
    rw [he] at hq
    rw [List.foldl_cons, backwardStep, he]
    dsimp only
    rw [backward_pack p (mem_vandermondePairs.mp hp').ne _ hq]
    exact ih hn' hs' _

/-- Multiplication and division by the full determinant on bounded arrays. -/
theorem vandermonde_runs (tmp : Box k m R) :
    let l := (vandermondePairs k).toList
    let Q := (vandermonde (X : Fin k → MvPolynomial (Fin k) R)).det * P
    l.length = k.choose 2 ∧
    (l.foldr forwardStep (pack m P, tmp)).1 = pack m Q ∧
    (l.foldl backwardStep (pack m Q, tmp)).1 = pack m P := by
  intro l Q
  have hs : l.toFinset = vandermondePairs k := Finset.toList_toFinset _
  have hn : l.Nodup := Finset.nodup_toList _
  have he : partialProduct P l.toFinset = Q := by rw [partialProduct, hs, prod_vandermondePairs]
  exact ⟨by simp [l], he ▸ forward_run h P hp l hn hs.le tmp,
    he ▸ backward_run h P hp l hn hs.le tmp⟩

omit h hp

/-- Two dense arrays need at most 2 k^k times the number of input labels.
This counts coefficient cells, independent of the number of passes. -/
theorem storage_bound (h : k ≤ m) :
    Fintype.card (Bool × (Fin k → Fin m)) = 2 * m ^ k ∧
    2 * m ^ k ≤ (2 * k ^ k) * m.choose k := by
  refine ⟨by simp, ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 (pow_le_pow_mul_choose h)

/-- Even when separate input and output vectors remain allocated. -/
theorem storage_bound_with_io (h : k ≤ m) :
    2 * m ^ k + 2 * m.choose k ≤ (2 * k ^ k + 2) * m.choose k := by
  rw [add_mul]
  exact Nat.add_le_add_right (storage_bound h).2 _

end RSFBase.DifferenceBuffer
