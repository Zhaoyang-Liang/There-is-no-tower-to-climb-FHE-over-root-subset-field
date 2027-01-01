import Artifact.Support.LinearAlgebra.TupleRows
import Artifact.Support.RootSubsetFields.Resultant

/-! # Extending values on root subsets to ordered tuples -/

noncomputable section
namespace RootSubsetFields
open RSFBase Polynomial Matrix
open scoped Matrix.Norms.L2Operator

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {k : ℕ}

/-- The complementary factor h_T evaluated at a labelled root. -/
def complementEval (α : ι → K) (i : ι) (T : Set.powersetCard ι k) : K :=
  (subsetPoly α T.valᶜ).eval (α i)

/-- The denominator is the same cross product used in the resultant formula. -/
theorem prod_complementEval (α : ι → K) (T : Set.powersetCard ι k) :
    ∏ i ∈ T.val, complementEval α i T = crossProduct α T.val := by
  simp only [complementEval, subsetPoly, eval_prod, eval_sub, eval_X, eval_C, crossProduct]

theorem prod_complementEval_eq_resultant (α : ι → K) (T : Set.powersetCard ι k) :
    ∏ i ∈ T.val, complementEval α i T =
      (subsetPoly α T.val).resultant (subsetPoly α T.valᶜ) := by
  rw [prod_complementEval, resultant_subsetPoly_compl]

theorem complementEval_eq_zero_of_notMem (α : ι → K) (i : ι) (T : Set.powersetCard ι k)
    (hi : i ∉ T.val) : complementEval α i T = 0 := by
  simp only [complementEval, subsetPoly, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (sub_self _)

theorem complementEval_ne_zero_iff {α : ι → K} (hinj : Function.Injective α)
    (i : ι) (T : Set.powersetCard ι k) : complementEval α i T ≠ 0 ↔ i ∈ T.val := by
  rw [complementEval, Ne, eval_subsetPoly_eq_zero_iff hinj, Finset.mem_compl, not_not]

/-- The column for T interpolates the indicator of T on the distinct tuples
and extends it to tuples that may have repeated coordinates. -/
def tupleExtension (k : ℕ) (α : ι → K) : Matrix (Fin k → ι) (Set.powersetCard ι k) K :=
  Matrix.of fun I T => (∏ a, complementEval α (I a) T) / crossProduct α T.val

theorem tupleExtension_apply (α : ι → K) (I : Fin k → ι) (T : Set.powersetCard ι k) :
    tupleExtension k α I T =
      (∏ a, (subsetPoly α T.valᶜ).eval (α (I a))) /
        (∏ i ∈ T.val, (subsetPoly α T.valᶜ).eval (α i)) := by
  rw [tupleExtension, Matrix.of_apply, ← prod_complementEval]
  rfl

theorem tupleExtension_const (α : ι → K) (i : ι) (T : Set.powersetCard ι k) :
    tupleExtension k α (fun _ => i) T =
      complementEval α i T ^ k / crossProduct α T.val := by
  rw [tupleExtension, Matrix.of_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Column T has support precisely T^k when the labels are distinct. -/
theorem tupleExtension_ne_zero_iff {α : ι → K} (hinj : Function.Injective α)
    (I : Fin k → ι) (T : Set.powersetCard ι k) :
    tupleExtension k α I T ≠ 0 ↔ ∀ a, I a ∈ T.val := by
  rw [tupleExtension, Matrix.of_apply, div_ne_zero_iff, and_iff_left (crossProduct_ne_zero hinj _),
    Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, complementEval_ne_zero_iff hinj]

/-- Every injection enumerates exactly one selected subset, on which the
corresponding row of the extension matrix is one. -/
theorem tupleExtension_embedding {α : ι → K} (hinj : Function.Injective α)
    (I : Fin k ↪ ι) (T : Set.powersetCard ι k) :
    tupleExtension k α I T = if Set.powersetCard.ofFinEmb k ι I = T then 1 else 0 := by
  split
  · next h =>
      have he : Finset.univ.map I = T.val := congrArg Subtype.val h
      have hp : (∏ a, complementEval α (I a) T) = crossProduct α T.val := by
        rw [← prod_complementEval, ← he, Finset.prod_map]
      rw [tupleExtension, Matrix.of_apply, hp, div_self (crossProduct_ne_zero hinj _)]
  · next h =>
      obtain ⟨i, hi, hi'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne _ _).mp h
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (show i ∈ Finset.univ.map I from hi)
      exact by_contra fun hn => hi' ((tupleExtension_ne_zero_iff hinj _ _).mp hn a)

/-- Restriction to one ordering of each subset is the identity matrix. -/
theorem tupleExtension_submatrix {α : ι → K} (hinj : Function.Injective α)
    (t : Set.powersetCard ι k → (Fin k ↪ ι)) (ht : ∀ T, Finset.univ.map (t T) = T.val) :
    (tupleExtension k α).submatrix (fun T => (t T : Fin k → ι)) id = 1 := by
  ext T U
  have he : Set.powersetCard.ofFinEmb k ι (t T) = T := Subtype.ext (ht T)
  rw [Matrix.submatrix_apply, tupleExtension_embedding hinj, he, Matrix.one_apply, id_eq]

/-- When the labels are linearly ordered, take the increasing tuple for each subset. -/
theorem tupleExtension_increasing {ι : Type*} [Fintype ι] [LinearOrder ι]
    {α : ι → K} (hinj : Function.Injective α) :
    (tupleExtension k α).submatrix
      (fun T => (Set.powersetCard.ofFinEmbEquiv.symm T : Fin k → ι)) id = 1 :=
  tupleExtension_submatrix hinj (fun T => (Set.powersetCard.ofFinEmbEquiv.symm T).toEmbedding)
    fun T => congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply T)

/-- A constant tuple attains the largest row norm. Column sparsity bounds
the squared operator norm by k^k times the squared norm of that row. -/
theorem tupleExtension_norm_sq_bounds [Nonempty ι] {𝕜 : Type*} [RCLike 𝕜]
    (α : ι → 𝕜) (hk : 0 < k) :
    let E := tupleExtension k α
    ∃ i : ι, (∀ I, (∑ T, ‖E I T‖ ^ 2) ≤ ∑ T, ‖E (fun _ => i) T‖ ^ 2) ∧
      (∑ T, ‖E (fun _ => i) T‖ ^ 2) ≤ ‖E‖ ^ 2 ∧
      ‖E‖ ^ 2 ≤ (k : ℝ) ^ k * ∑ T, ‖E (fun _ => i) T‖ ^ 2 :=
  l2_opNorm_sq_tuple_rows_bounds (complementEval α) (fun T => crossProduct α T.val)
    hk (fun T : Set.powersetCard ι k => T.val) (b := k)
    (fun T => le_of_eq T.property) (complementEval_eq_zero_of_notMem α)

end RootSubsetFields
