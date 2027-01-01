import Artifact.Support.LinearAlgebra.GridNTTProduct

/-! # Separating a tensor transform into single-axis passes -/

noncomputable section
namespace RSFBase
open Matrix Finset

variable {k n : ℕ} {R : Type*} [CommSemiring R]

/-- All coordinates except for the axis along which this line varies. -/
abbrev GridLineKey (n : ℕ) (a : Fin k) := {b : Fin k // b ≠ a} → Fin n

/-- The different lines processed in a full sweep through all axes. -/
abbrev GridLines (k n : ℕ) := Σ a : Fin k, GridLineKey n a

/-- A grid point has a unique line and a unique position on that line. -/
def gridLineEquiv (n : ℕ) (a : Fin k) :
    (Fin k → Fin n) ≃ Fin n × GridLineKey n a :=
  Equiv.piSplitAt a (fun _ => Fin n)

theorem gridLineKey_card (n : ℕ) (a : Fin k) :
    Nat.card (GridLineKey n a) = n ^ (k - 1) := by
  rw [GridLineKey, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]
  simp only [Ne, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

theorem gridLines_card (k n : ℕ) :
    Nat.card (GridLines k n) = k * n ^ (k - 1) := by
  rw [GridLines, Nat.card_sigma]
  simp only [gridLineKey_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Apply one transform on each line parallel to a fixed axis. -/
def gridAxisPass (M : Matrix (Fin n) (Fin n) R) (a : Fin k)
    (u : (Fin k → Fin n) → R) (x : Fin k → Fin n) : R :=
  ∑ t : Fin n, M (x a) t * u (Function.update x a t)

/-- This is the single-axis specification. Different line keys are independent,
so one pair of buffers can be reused after a line is written back. -/
theorem gridAxisPass_line (M : Matrix (Fin n) (Fin n) R) (a : Fin k)
    (u : (Fin k → Fin n) → R) (v : GridLineKey n a) (t : Fin n) :
    gridAxisPass M a u ((gridLineEquiv n a).symm (t, v)) =
      (M *ᵥ (fun j => u ((gridLineEquiv n a).symm (j, v)))) t := by
  let x := (gridLineEquiv n a).symm (t, v)
  have he := (gridLineEquiv n a).apply_symm_apply (t, v)
  have hx : x a = t := congrArg Prod.fst he
  have hu (j : Fin n) : Function.update x a j = (gridLineEquiv n a).symm (j, v) := by
    apply (gridLineEquiv n a).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact Function.update_self a j x
    · funext b
      exact (Function.update_of_ne b.property j x).trans (congrFun (congrArg Prod.snd he) b)
  change (∑ j, M (x a) j * u (Function.update x a j)) = _
  simp only [hx, hu]
  rfl

private def partialEntry (M : Matrix (Fin n) (Fin n) R) (s : Finset (Fin k))
    (x y : Fin k → Fin n) (i : Fin k) : R :=
  if i ∈ s then M (x i) (y i) else if x i = y i then 1 else 0

private def partialPass (M : Matrix (Fin n) (Fin n) R) (s : Finset (Fin k))
    (u : (Fin k → Fin n) → R) (x : Fin k → Fin n) : R :=
  ∑ y, (∏ i, partialEntry M s x y i) * u y

private theorem partialPass_insert (M : Matrix (Fin n) (Fin n) R) {a : Fin k}
    {s : Finset (Fin k)} (ha : a ∉ s) (u : (Fin k → Fin n) → R) :
    gridAxisPass M a (partialPass M s u) = partialPass M (insert a s) u := by
  funext x
  simp only [gridAxisPass, partialPass, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single_of_mem (y a) (Finset.mem_univ _)]
  · have hrest : (∏ i ∈ univ.erase a, partialEntry M s (Function.update x a (y a)) y i) =
        ∏ i ∈ univ.erase a, partialEntry M (insert a s) x y i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hia := (mem_erase.mp hi).1
      simp [partialEntry, hia]
    rw [← Finset.mul_prod_erase univ
      (partialEntry M s (Function.update x a (y a)) y) (mem_univ a),
      ← Finset.mul_prod_erase univ (partialEntry M (insert a s) x y) (mem_univ a), hrest]
    simp [partialEntry, ha, mul_assoc]
  · intro j _ hj
    have he : partialEntry M s (Function.update x a j) y a = 0 := by
      simp [partialEntry, ha, hj]
    rw [Finset.prod_eq_zero (mem_univ a) he, zero_mul, mul_zero]

private theorem gridAxisPass_fold (M : Matrix (Fin n) (Fin n) R)
    (u : (Fin k → Fin n) → R) (l : List (Fin k)) (hl : l.Nodup) :
    l.foldr (gridAxisPass M) u = partialPass M l.toFinset u := by
  induction l with
  | nil =>
    have he : partialPass M (∅ : Finset (Fin k)) u =
        tensorPowerMatrix k (1 : Matrix (Fin n) (Fin n) R) *ᵥ u := by
      funext x
      simp [partialPass, partialEntry, mulVec, dotProduct, tensorPowerMatrix_apply,
        Matrix.one_apply]
    rw [List.foldr_nil, List.toFinset_nil, he, tensorPowerMatrix_one, one_mulVec]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, List.toFinset_cons, ih hl.2,
      partialPass_insert M (by simpa using hl.1)]

/-- One single-axis pass for each element of the finite index set gives the tensor transform used by the grid product. -/
theorem tensorPowerMatrix_eq_gridAxisPass (M : Matrix (Fin n) (Fin n) R)
    (u : (Fin k → Fin n) → R) :
    tensorPowerMatrix k M *ᵥ u = (univ : Finset (Fin k)).toList.foldr (gridAxisPass M) u := by
  rw [gridAxisPass_fold M u _ (nodup_toList _), toList_toFinset]
  funext x
  simp [partialPass, partialEntry, mulVec, dotProduct, tensorPowerMatrix_apply]

/-- The full product has two forward sweeps and one inverse sweep. The middle
stage forms one product per increasing tuple and restores its signed orbit. -/
theorem gridProduct_eq_axisPass {K : Type*} [Field K] (ζ : K)
    (u v : (Fin k → Fin n) → K) :
    let axes := (univ : Finset (Fin k)).toList
    let forward := axes.foldr (gridAxisPass (nttMatrix n ζ))
    let backward := axes.foldr (gridAxisPass ((n : K)⁻¹ • nttMatrix n ζ⁻¹))
    gridProduct ζ u v =
      backward (signedFrequencyExtension (compressedProducts (forward u) (forward v))) := by
  simp only [gridProduct, gridINTT, gridNTT, tensorPowerMatrix_eq_gridAxisPass]

end RSFBase
