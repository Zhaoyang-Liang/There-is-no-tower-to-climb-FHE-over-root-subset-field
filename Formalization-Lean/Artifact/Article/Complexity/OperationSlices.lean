import Artifact.Support.Polynomial.ContractTriple
import Artifact.Support.LinearAlgebra.GridFrequency
import Artifact.Support.Polynomial.GridNTTReduce
import Artifact.Article.Fields.Trinomial

/-! # The bivariate slices of the actual triple contraction -/

noncomputable section
namespace RSF.OperationCost
open RSFBase Set MvPolynomial

variable {m n : ℕ} {B ι : Type*} [Fintype B] [Fintype ι]

private theorem permTwo (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have hne := σ.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  by_cases h : σ 0 = 0
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h
    · change σ 1 = 1
      omega
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · change σ 0 = 1
      omega
    · change σ 1 = 0
      omega

private theorem liftSwap (l : Fin m) (q : Fin 2 → Fin m) :
    (Fin.cons l (q ∘ Equiv.swap (0 : Fin 2) 1) : Fin 3 → Fin m) =
      (Fin.cons l q : Fin 3 → Fin m) ∘ Equiv.swap 1 2 := by
  funext i
  fin_cases i <;> rfl

/-- The input slice fixes the first coordinate of a signed triple. -/
def digitSlice (d : ι → powersetCard (Fin m) 3 → ℤ)
    (j : ι × Fin m) : MvPolynomial (Fin 2) ℤ :=
  gridPolynomial (fun q => signedFrequencyExtension (d j.1) (Fin.cons j.2 q))

def digitPairs (d : ι → powersetCard (Fin m) 3 → ℤ)
    (j : ι × Fin m) (J : powersetCard (Fin m) 2) : ℤ :=
  signedFrequencyExtension (d j.1) (Fin.cons j.2 (frequencyTuple J))

omit [Fintype ι] in
/-- Each slice is a linear combination of bivariate alternants. This also
retains the diagonal zero after reduction to characteristic two. -/
theorem digitSlice_eq (hm : 2 ≤ m) (d : ι → powersetCard (Fin m) 3 → ℤ)
    (j : ι × Fin m) :
    digitSlice d j = alternantCombination hm (digitPairs d j) := by
  have he (q : Fin 2 → Fin m) :
      signedFrequencyExtension (d j.1) (Fin.cons j.2 q) =
        gridCoeffs m (alternantCombination hm (digitPairs d j)) q := by
    rw [gridCoeffs_alternantCombination]
    by_cases hq : Function.Injective q
    · obtain ⟨J, σ, rfl⟩ := exists_frequencyTuple_perm q hq
      rw [signedFrequencyExtension_perm]
      rcases permTwo σ with rfl | rfl
      · simp [digitPairs]
      · rw [liftSwap, signedFrequencyExtension_comp_perm,
          Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
        rfl
    · have hz : ¬Function.Injective (Fin.cons j.2 q : Fin 3 → Fin m) := by
        intro h
        apply hq
        intro a b h'
        have he : a.succ = b.succ := h (by simpa only [Fin.cons_succ] using h')
        exact Fin.succ_injective _ he
      rw [signedFrequencyExtension_repeated _ _ hz, signedFrequencyExtension_repeated _ _ hq]
  rw [digitSlice, funext he]
  exact gridPolynomial_gridCoeffs _ _ (degreeOf_alternantCombination_lt hm _)

variable (hm : 3 ≤ m) (L : B → Matrix (Fin m) (Fin m) ℤ)
  (W : B → ι → powersetCard (Fin m) 3 → ℤ)

/-- Entries after multiplying by the first-variable column and reducing
that coordinate, before any transform in the remaining two coordinates. -/
def keyEntries (i : Fin m) (j : ι × Fin m) : (Fin 2 → Fin m) → ℤ :=
  contractOffline (intTrinomial m) L
    (fun b r => gridCoeffs m (monomialCombination hm (W b r))) j.1 j.2 i

def keySlice (i : Fin m) (j : ι × Fin m) : MvPolynomial (Fin 2) ℤ :=
  gridPolynomial (keyEntries hm L W i j)

omit [Fintype ι] in
theorem keyEntries_perm (i : Fin m) (j : ι × Fin m) (q : Fin 2 → Fin m)
    (σ : Equiv.Perm (Fin 2)) :
    keyEntries hm L W i j (q ∘ σ) = keyEntries hm L W i j q := by
  rcases permTwo σ with rfl | rfl
  · rfl
  simp only [keyEntries, contractOffline, liftSwap, gridCoeffs_monomialCombination_perm]

omit [Fintype ι] in
theorem keyEntries_zero (i : Fin m) (j : ι × Fin m) (q : Fin 2 → Fin m)
    (a : Fin 2) (ha : m - 3 < (q a).val) : keyEntries hm L W i j q = 0 := by
  rw [keyEntries, contractOffline]
  refine Finset.sum_eq_zero fun z _ => ?_
  have hz : gridCoeffs m (monomialCombination hm (W z.1 j.1)) (Fin.cons z.2.2 q) = 0 := by
    by_contra h
    have he := (monomial_le_degreeOf a.succ (mem_support_iff.mpr h)).trans
      (degreeOf_monomialCombination_le hm (W z.1 j.1) a.succ)
    change ((Fin.cons z.2.2 q : Fin 3 → Fin m) a.succ).val ≤ m - 3 at he
    rw [Fin.cons_succ] at he
    exact ha.not_ge he
  rw [hz, mul_zero, zero_mul]

variable {K : Type*} [Field K]

omit [Fintype ι] in
theorem keySlice_degree (i : Fin m) (j : ι × Fin m) (a : Fin 2) :
    (MvPolynomial.map (algebraMap ℤ K) (keySlice hm L W i j)).degreeOf a ≤ m - 3 := by
  apply Nat.le_of_lt_succ
  refine (degreeOf_lt_iff (Nat.succ_pos _)).mpr fun e he => ?_
  have hs := support_map_subset (algebraMap ℤ K) (keySlice hm L W i j) he
  unfold keySlice gridPolynomial at hs
  obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (support_sum hs)
  have heq := Finset.mem_singleton.mp (support_monomial_subset hq)
  rw [heq]
  change (q a).val < (m - 3).succ
  by_contra h
  have hz := keyEntries_zero hm L W i j q a (by omega)
  simp [hz] at hq

omit [Fintype ι] in
theorem keySlice_perm (i : Fin m) (j : ι × Fin m) (x : Fin 2 → K)
    (σ : Equiv.Perm (Fin 2)) :
    aeval (x ∘ σ) (MvPolynomial.map (algebraMap ℤ K) (keySlice hm L W i j)) =
      aeval x (MvPolynomial.map (algebraMap ℤ K) (keySlice hm L W i j)) := by
  simp only [keySlice, gridPolynomial, map_sum, map_monomial, aeval_monomial,
    Algebra.algebraMap_self_apply]
  symm
  apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl (Fin m)))
  intro q
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  change (algebraMap ℤ K) (keyEntries hm L W i j q) * (∏ a, x a ^ (q a).val) =
    (algebraMap ℤ K) (keyEntries hm L W i j (q ∘ σ)) *
      (∏ a, x (σ a) ^ (q (σ a)).val)
  rw [keyEntries_perm, Equiv.prod_comp σ (fun a => x a ^ (q a).val)]

theorem contractTriple_eq_sum (d : ι → powersetCard (Fin m) 3 → ℤ) (x : Fin 3 → Fin m) :
    contractTriple (intTrinomial m) hm L W d x =
    gridCoeffs m (gridReduce (intTrinomial m)
      (∑ j : ι × Fin m, digitSlice d j * keySlice hm L W (x 0) j)) (Fin.tail x) := by
  rw [contractTriple, contractOnline_eq_gridReduce, Fintype.sum_prod_type]
  simp only [gridReduce_sum, gridCoeffs_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]
  rfl

end RSF.OperationCost
