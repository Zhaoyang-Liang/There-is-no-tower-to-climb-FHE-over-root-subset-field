import Artifact.Support.Combinatorics.Involution

/-! # Lower bounds and a sharp example for replacement counts -/

namespace RSFBase

/-- Unimodality and symmetry of binomial coefficients give a lower bound
at any point in the closed interval [r, n-r]. -/
theorem choose_le_of_between {n r u : ℕ} (hl : r ≤ u) (hr : u + r ≤ n) :
    n.choose r ≤ n.choose u := by
  have mono {j : ℕ} (hj : r ≤ j) (hj' : j ≤ n / 2) : n.choose r ≤ n.choose j := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : u ≤ n / 2
  · exact mono hl h
  · rw [← Nat.choose_symm (show u ≤ n by omega)]
    exact mono (by omega) (by omega)

/-- A nonzero replacement distance below the middle level gives at least m-k choices. -/
theorem replacement_bound {m k u : ℕ} (hsmall : 2 * k < m) (hu : 0 < u) (huk : u ≤ k) :
    m - k ≤ k.choose u * (m - k).choose u := by
  calc
    m - k = (m - k).choose 1 := (Nat.choose_one_right _).symm
    _ ≤ (m - k).choose u := choose_le_of_between hu (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.choose_pos huk)

/-- The one-replacement count is minimal when 3k < m. -/
theorem replacement_min_of_three_mul_lt {m k u : ℕ} (hm : 3 * k < m)
    (hu : 0 < u) (huk : u ≤ k) : k * (m - k) ≤ k.choose u * (m - k).choose u := by
  by_cases h : u = 1
  · simp [h]
  calc
    k * (m - k) ≤ (m - k).choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide), Nat.mul_comm k (m - k),
        Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ (m - k).choose u := choose_le_of_between (by omega) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.choose_pos huk)

/-- The parameter range used for the root-subset application. -/
theorem replacement_min_bound {m k u : ℕ} (hk : 3 ≤ k) (hm : 2 * k ^ 2 ≤ m)
    (hu : 0 < u) (huk : u ≤ k) : k * (m - k) ≤ k.choose u * (m - k).choose u := by
  have := Nat.mul_le_mul_right k hk
  rw [Nat.pow_two] at hm
  exact replacement_min_of_three_mul_lt (by omega) hu huk

/-- Choose whole pairs and one point from an unused pair. Its image under
the involution differs by exactly one replacement. -/
theorem exists_one_replacement {ι : Type*} [Finite ι] [DecidableEq ι] (c : Equiv.Perm ι)
    (hinv : Function.Involutive c) (hfree : ∀ i, c i ≠ i)
    {k : ℕ} (hk : Odd k) (hkm : k < Nat.card ι) :
    ∃ T : Set.powersetCard ι k, (T.val \ T.val.map c.toEmbedding).card = 1 := by
  obtain ⟨e, he⟩ := pairs_of_involution c hinv hfree
  rw [Nat.odd_iff] at hk
  let univ := (Finset.univ : Finset (Fin (Nat.card ι / 2)))
  have hlt : k / 2 < univ.card := by
    simp only [univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hlt.le
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (hS.trans_lt hlt)
  let A := expandPairs e S
  let x := e (i, false)
  have hx : x ∉ A := (mem_expandPairs e S i false).not.mpr hi
  have ha : A.map c.toEmbedding = A := (fixed_iff_expandPairs e c hinv he A).mpr ⟨S, rfl⟩
  have hc : (insert x A).card = k := by
    rw [Finset.card_insert_of_notMem hx, show A = expandPairs e S from rfl, card_expandPairs, hS]
    omega
  refine ⟨⟨insert x A, hc⟩, ?_⟩
  change (insert x A \ (insert x A).map c.toEmbedding).card = 1
  have hx' : x ∉ insert (c x) A := by simp [hx, (hfree x).symm]
  rw [Finset.map_insert, ha, Equiv.toEmbedding_apply, Finset.insert_sdiff_of_notMem _ hx',
    Finset.sdiff_insert]
  simp

end RSFBase
