import Artifact.Article.Arithmetic.TripleLookup

/-! # The six signed terms for the change of basis in three variables -/

namespace RSF

open RSFBase MvPolynomial Set Triple

namespace Triple

private theorem monomial_exp (a b c : ℕ) :
    monomial (exp a b c) (1 : ℤ) =
      (X 0 : MvPolynomial (Fin 3) ℤ) ^ a * X 1 ^ b * X 2 ^ c := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp

/-- Expand the Vandermonde determinant with the three positive terms first. -/
theorem det_vandermonde_three :
    (Matrix.vandermonde (X : Fin 3 → MvPolynomial (Fin 3) ℤ)).det =
      monomial (exp 0 1 2) 1 + monomial (exp 1 2 0) 1 + monomial (exp 2 0 1) 1 -
      monomial (exp 0 2 1) 1 - monomial (exp 1 0 2) 1 - monomial (exp 2 1 0) 1 := by
  rw [Matrix.det_fin_three]
  simp [Matrix.vandermonde_apply, monomial_exp]
  ring

end Triple

variable {m : ℕ} (h : 3 ≤ m) (u v : powersetCard (Fin m) 3 → ℤ)
  (hpoly : (Matrix.vandermonde (X : Fin 3 → MvPolynomial (Fin 3) ℤ)).det *
    monomialCombination h u = alternantCombination h v)

include hpoly

/-- Each shifted lookup uses integer subtraction before testing the bounds. -/
theorem triple_conversion {a b c : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ ↑(m-3 : ℕ)) :
    tripleEntry h v a b c =
      tripleEntry h u a b c + tripleEntry h u (a-1) (b-1) (c+2) +
        tripleEntry h u (a-2) (b+1) (c+1) - tripleEntry h u a (b-1) (c+1) -
        tripleEntry h u (a-1) (b+1) c - tripleEntry h u (a-2) b (c+2) := by
  have hb : Valid m a b c := by unfold Valid; omega
  rw [← tripleEntry_alternant h v hb hab hbc, ← hpoly, det_vandermonde_three]
  simp only [sub_mul, add_mul, coeff_sub, coeff_add, coeff_shift, tripleEntry,
    Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Int.toNat_of_nonneg ha, Int.toNat_of_nonneg (ha.trans hab),
    Int.toNat_of_nonneg ((ha.trans hab).trans hbc)]
  ring_nf

/-- Solving the same identity for its leading input. -/
theorem triple_conversion_inverse {a b c : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ ↑(m-3 : ℕ)) :
    tripleEntry h u a b c =
      tripleEntry h v a b c - tripleEntry h u (a-1) (b-1) (c+2) -
        tripleEntry h u (a-2) (b+1) (c+1) + tripleEntry h u a (b-1) (c+1) +
        tripleEntry h u (a-1) (b+1) c + tripleEntry h u (a-2) b (c+2) := by
  rw [triple_conversion h u v hpoly ha hab hbc hc]
  abel

omit hpoly

namespace Triple

/-- A sign followed by the three signed lookup indices. -/
abbrev Step := Bool × ℤ × ℤ × ℤ

/-- Keep all five occurrences, even when two lookups coincide after sorting. -/
def shifts (a b c : ℤ) : List Step :=
  [(true, a-1, b-1, c+2), (true, a-2, b+1, c+1), (false, a, b-1, c+1),
    (false, a-1, b+1, c), (false, a-2, b, c+2)]

theorem sorted_sum (a b c : ℤ) : ∑ i, sorted a b c i = a + b + c := by
  simp only [sorted, Function.comp_apply]
  rw [Equiv.sum_comp (Tuple.sort ![a,b,c]) ![a,b,c], Fin.sum_univ_three]
  rfl

private theorem sorted_first_le (a b c : ℤ) (j : Fin 3) :
    sorted a b c 0 ≤ ![a,b,c] j := by
  have hl := sorted_monotone a b c (Fin.zero_le ((Tuple.sort ![a,b,c]).symm j))
  simpa only [sorted, Function.comp_apply, Equiv.apply_symm_apply] using hl

private theorem earlier_of_first {a b c x y z : ℤ} (hx : x < a) :
    toLex (sorted x y z) < toLex ![a,b,c] :=
  ⟨0, fun _ h => (not_lt_of_ge (Fin.zero_le _) h).elim,
    lt_of_le_of_lt (sorted_first_le x y z 0) hx⟩

private theorem earlier_second {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    toLex (sorted a (b-1) (c+1)) < toLex ![a,b,c] := by
  rcases hab.eq_or_lt with he | hl
  · have hb : b-1 < a := by omega
    exact ⟨0, fun _ h => (not_lt_of_ge (Fin.zero_le _) h).elim,
      lt_of_le_of_lt (sorted_first_le a (b-1) (c+1) 1) hb⟩
  · rw [sorted_eq (by omega : a ≤ b-1) (by omega : b-1 ≤ c+1)]
    refine ⟨1, ?_, show b-1 < b by omega⟩
    intro j hj
    rw [show j = 0 by omega]
    rfl

/-- The inverse only consults earlier triples of the same degree. This also
holds for out-of-range lookups, which are already known to vanish. -/
theorem shifts_precede {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c)
    (s : Step) (hs : s ∈ shifts a b c) :
    let t := sorted s.2.1 s.2.2.1 s.2.2.2
    toLex t < toLex ![a,b,c] ∧ (∑ i, t i) = a+b+c := by
  simp only [shifts, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> constructor
  all_goals first
    | exact earlier_second hab hbc
    | apply earlier_of_first; omega
    | rw [sorted_sum]; ring

/-- Each step performs one signed update and increments the operation count. -/
def update (forward : Bool) (read : ℤ → ℤ → ℤ → ℤ) (state : ℤ × ℕ) (s : Step) : ℤ × ℕ :=
  let z := read s.2.1 s.2.2.1 s.2.2.2
  (if s.1 = forward then state.1 + z else state.1 - z, state.2 + 1)

def run (forward : Bool) (read : ℤ → ℤ → ℤ → ℤ) (initial a b c : ℤ) : ℤ × ℕ :=
  (shifts a b c).foldl (update forward read) (initial, 0)

end Triple

include hpoly in
/-- Each direction uses five additions or subtractions, including updates by zero. -/
theorem triple_conversion_cost {a b c : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ ↑(m-3 : ℕ)) :
    run true (tripleEntry h u) (tripleEntry h u a b c) a b c = (tripleEntry h v a b c, 5) ∧
    run false (tripleEntry h u) (tripleEntry h v a b c) a b c = (tripleEntry h u a b c, 5) := by
  constructor
  · exact Prod.ext (triple_conversion h u v hpoly ha hab hbc hc).symm rfl
  · exact Prod.ext (triple_conversion_inverse h u v hpoly ha hab hbc hc).symm rfl

namespace Triple

private theorem fold_updates_congr (read read' : ℤ → ℤ → ℤ → ℤ) (steps : List Step)
    (he : ∀ s ∈ steps, read s.2.1 s.2.2.1 s.2.2.2 = read' s.2.1 s.2.2.1 s.2.2.2)
    (init : ℤ × ℕ) :
    steps.foldl (update false read) init = steps.foldl (update false read') init := by
  induction steps generalizing init with
  | nil => rfl
  | cons s l ih =>
    have hs : update false read init s = update false read' init s := by
      simp only [update, he s (List.mem_cons_self ..)]
    rw [List.foldl_cons, List.foldl_cons, hs]
    exact ih (fun t ht => he t (List.mem_cons_of_mem _ ht)) _

end Triple

include hpoly in
/-- A partially recovered vector suffices for an inverse update. No values
outside the preceding portion of this degree block enter the calculation. -/
theorem triple_inverse_step {a b c : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ ↑(m-3 : ℕ))
    (w : powersetCard (Fin m) 3 → ℤ)
    (prior : ∀ p : RectTuple 3 m, (∑ i, ((p i).val : ℤ)) = a+b+c →
      toLex (fun i => ((p i).val : ℤ)) < toLex ![a,b,c] →
      w (tupleSubsetEquiv h p) = u (tupleSubsetEquiv h p)) :
    run false (tripleEntry h w) (tripleEntry h v a b c) a b c = (tripleEntry h u a b c, 5) := by
  refine Eq.trans ?_ (triple_conversion_cost h u v hpoly ha hab hbc hc).2
  apply fold_updates_congr
  intro s hs
  by_cases hb : Valid m s.2.1 s.2.2.1 s.2.2.2
  · rw [tripleEntry_valid h w hb, tripleEntry_valid h u hb]
    have he : (fun i => ((rect hb i).val : ℤ)) = sorted s.2.1 s.2.2.1 s.2.2.2 :=
      funext fun i => Int.toNat_of_nonneg (sorted_bounds hb i).1
    have hl := shifts_precede hab hbc s hs
    apply prior
    · exact (congrArg (fun f : Fin 3 → ℤ => ∑ i, f i) he).trans hl.2
    · rw [he]
      exact hl.1
  · rw [tripleEntry_invalid h w hb, tripleEntry_invalid h u hb]

/-- These are all the sorted nonnegative triples in degree three. -/
theorem degree_three_triples {a b c : ℤ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (ht : a+b+c = 3) :
    (a = 0 ∧ b = 0 ∧ c = 3) ∨ (a = 0 ∧ b = 1 ∧ c = 2) ∨
      (a = 1 ∧ b = 1 ∧ c = 1) := by omega

private theorem zero_neg_left {x y z : ℤ} (hx : x < 0) :
    tripleEntry h u x y z = 0 := tripleEntry_invalid h u (fun hb => hx.not_ge hb.1)

private theorem zero_neg_middle {x y z : ℤ} (hy : y < 0) :
    tripleEntry h u x y z = 0 := tripleEntry_invalid h u (fun hb => hy.not_ge hb.2.2.1)

open Matrix in
include hpoly in
/-- The two negative occurrences at 102 and 021 both read 012. -/
theorem triple_degree_three_matrix (hm : 6 ≤ m) :
    ![tripleEntry h v 0 0 3, tripleEntry h v 0 1 2, tripleEntry h v 1 1 1] =
      !![(1 : ℤ), 0, 0; -1, 1, 0; 1, -2, 1] *ᵥ
        ![tripleEntry h u 0 0 3, tripleEntry h u 0 1 2, tripleEntry h u 1 1 1] := by
  have h102 : tripleEntry h u 1 0 2 = tripleEntry h u 0 1 2 := by
    apply tripleEntry_sorted_eq h u (by unfold Valid; omega) (by unfold Valid; omega)
    have he : (![1,0,2] : Fin 3 → ℤ) = ![0,1,2] ∘ Equiv.swap 0 1 := by
      funext i
      fin_cases i <;> decide
    rw [sorted, he, Tuple.comp_perm_comp_sort_eq_comp_sort]
    rfl
  have h021 : tripleEntry h u 0 2 1 = tripleEntry h u 0 1 2 := by
    apply tripleEntry_sorted_eq h u (by unfold Valid; omega) (by unfold Valid; omega)
    have he : (![0,2,1] : Fin 3 → ℤ) = ![0,1,2] ∘ Equiv.swap 1 2 := by
      funext i
      fin_cases i <;> decide
    rw [sorted, he, Tuple.comp_perm_comp_sort_eq_comp_sort]
    rfl
  have h0 := triple_conversion h u v hpoly (a := 0) (b := 0) (c := 3)
    (by omega) (by omega) (by omega) (by omega)
  have h1 := triple_conversion h u v hpoly (a := 0) (b := 1) (c := 2)
    (by omega) (by omega) (by omega) (by omega)
  have h2 := triple_conversion h u v hpoly (a := 1) (b := 1) (c := 1)
    (by omega) (by omega) (by omega) (by omega)
  norm_num [zero_neg_left h u (show (-1:ℤ) < 0 by decide),
    zero_neg_left h u (show (-2:ℤ) < 0 by decide),
    zero_neg_middle h u (show (-1:ℤ) < 0 by decide), h102, h021] at h0 h1 h2
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2] <;> ring

end RSF
