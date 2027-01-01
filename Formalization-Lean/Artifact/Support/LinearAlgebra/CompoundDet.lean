import Artifact.Support.LinearAlgebra.Compound
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Determinant of a compound matrix -/

noncomputable section
namespace RSFBase
open Set Matrix

variable {I R F : Type*} [Fintype I] [CommRing R] [Field F] {k : ℕ}

/-- Each fixed subset of size at most k occurs in a binomial number of k-subsets. -/
theorem prod_subset_powersetCard {M : Type*} [CommMonoid M] [DecidableEq I]
    (u : Finset I) (hu : u.card ≤ k) (x : M) :
    (∏ s : powersetCard I k, if u ⊆ s.val then x else 1) =
      x ^ (Fintype.card I - u.card).choose (k - u.card) := by
  refine (Finset.prod_subtype (p := fun s => s ∈ powersetCard I k) (Finset.univ.powersetCard k)
    (fun _ => Finset.mem_powersetCard_univ) (fun s : Finset I => if u ⊆ s then x else 1)).symm.trans ?_
  rw [← Finset.prod_filter, Finset.prod_const,
    Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ u) hu, Finset.card_univ]

/-- The product of all k-fold products counts each factor once for each
choice of its k-1 companions. -/
theorem prod_powersetCard_prod {M : Type*} [CommMonoid M] (hk : 1 ≤ k) (f : I → M) :
    (∏ s : powersetCard I k, ∏ i ∈ s.val, f i) =
      (∏ i, f i) ^ (Fintype.card I - 1).choose (k - 1) := by
  classical
  have he (s : powersetCard I k) :
      (∏ i ∈ s.val, f i) = ∏ i : I, if i ∈ s.val then f i else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [he]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa only [Finset.singleton_subset_iff, Finset.card_singleton] using
    prod_subset_powersetCard ({i} : Finset I) (by simpa using hk) (f i)

/-- If all off-diagonal entries run from one block to the other in a single
direction, only the identity permutation contributes to the determinant. -/
private theorem det_of_offDiag [DecidableEq I] (A : Matrix I I R) (p : I → Prop)
    (hp : ∀ i j, i ≠ j → A i j ≠ 0 → p i ∧ ¬ p j) :
    A.det = ∏ i, A i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm I)]
  · simp
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! he
      exact hσ (Equiv.ext he)
    by_cases h : A (σ i) i = 0
    · rw [Finset.prod_eq_zero (f := fun j => A (σ j) j) (Finset.mem_univ i) h, smul_zero]
    · have hz : A (σ (σ i)) (σ i) = 0 := by
        by_contra hn
        exact (hp _ _ (σ.injective.ne hi) hn).2 (hp _ _ hi h).1
      rw [Finset.prod_eq_zero (f := fun j => A (σ j) j) (Finset.mem_univ (σ i)) hz, smul_zero]
  · simp

variable [LinearOrder I]

/-- A diagonal matrix with one arbitrary row has a two-block triangular compound
matrix, according to whether each indexing subset contains that row. -/
private theorem det_compound_of_row (hk : 1 ≤ k) (A : Matrix I I R) (i : I)
    (ha : ∀ a b, a ≠ b → A a b ≠ 0 → a = i) :
    (compound k A).det = A.det ^ (Fintype.card I - 1).choose (k - 1) := by
  have hminor (s t : powersetCard I k) (hst : s ≠ t) (hne : compound k A s t ≠ 0) :
      i ∈ s ∧ i ∉ t := by
    obtain ⟨x, hxs, hxt⟩ := (powersetCard.exists_mem_notMem_iff_ne s t).mp hst
    suffices hx : x = i by exact hx ▸ ⟨hxs, hxt⟩
    by_contra hi
    simp only [Set.mem_range, not_exists,
      ← powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hxs hxt
    obtain ⟨j, rfl⟩ := hxs
    apply hne
    rw [compound_entry]
    refine Matrix.det_eq_zero_of_row_eq_zero j fun l => ?_
    by_contra hn
    exact hi (ha _ _ (Ne.symm (hxt l)) hn)
  have hrow (a b : I) (hab : a ≠ b) (hn : A a b ≠ 0) : a = i ∧ b ≠ i :=
    ⟨ha a b hab hn, fun hb => hab ((ha a b hab hn).trans hb.symm)⟩
  rw [det_of_offDiag _ (fun s => i ∈ s) hminor, det_of_offDiag _ (fun a => a = i) hrow,
    ← prod_powersetCard_prod hk]
  refine Finset.prod_congr rfl fun s _ => ?_
  let e := powersetCard.ofFinEmbEquiv.symm s
  have hs : Finset.univ.map e.toEmbedding = s.val :=
    congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply s)
  rw [compound_entry, det_of_offDiag (A.submatrix e e) (fun j => e j = i)
    (fun a b hab hn => hrow _ _ (e.injective.ne hab) hn), ← hs, Finset.prod_map]
  rfl

/-- The determinant of the k-th compound is the determinant raised to the number
of k-subsets through one fixed index. Singular matrices are allowed. -/
theorem det_compound (hk : 1 ≤ k) (h : k ≤ Fintype.card I) (A : Matrix I I F) :
    (compound k A).det = A.det ^ (Fintype.card I - 1).choose (k - 1) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hk.trans h)
  apply Matrix.diagonal_transvection_induction
    (fun B => (compound k B).det = B.det ^ (Fintype.card I - 1).choose (k - 1)) A
  · intro D _
    exact det_compound_of_row hk _ i fun a b hab hn => (hn (diagonal_apply_ne D hab)).elim
  · intro t
    refine det_compound_of_row hk _ t.i fun a b hab hn => ?_
    by_contra hi
    exact hn (by simp [TransvectionStruct.toMatrix, transvection, Matrix.one_apply_ne hab,
      Ne.symm hi])
  · intro B C hB hC
    rw [compound_mul, Matrix.det_mul, Matrix.det_mul, hB, hC, mul_pow]

/-- Each ordered pair of distinct elements occurs in precisely the k-subsets
obtained by choosing k-2 further elements. For k ≤ 1 there are no such subsets. -/
theorem prod_powersetCard_prod_pairs {I M : Type*} [Fintype I] [CommMonoid M]
    (k : ℕ) (f : I → I → M) (hf : ∀ i, f i i = 1) :
    (∏ s : powersetCard I k, ∏ i ∈ s.val, ∏ j ∈ s.val, f i j) =
      (∏ i, ∏ j, f i j) ^ (if 2 ≤ k then (Fintype.card I - 2).choose (k - 2) else 0) := by
  classical
  have he (s : powersetCard I k) :
      (∏ i ∈ s.val, ∏ j ∈ s.val, f i j) =
      ∏ i : I, ∏ j : I, if ({i, j} : Finset I) ⊆ s.val then f i j else 1 := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, ite_and,
      ← Finset.ite_prod_one, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [he]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [hf]
  have hc : ({i, j} : Finset I).card = 2 := by simp [hij]
  split_ifs with hk
  · simpa only [hc] using
      prod_subset_powersetCard ({i, j} : Finset I) (hc.le.trans hk) (f i j)
  · rw [pow_zero]
    refine Finset.prod_eq_one fun s _ => ite_eq_right fun hs => ?_
    exact hk (hc.ge.trans ((Finset.card_le_card hs).trans s.property.le))

end RSFBase
