import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.BigOperators.Intervals

/-! # Assigning distinct generating tuples to finite fields -/

namespace RSFBase

open Polynomial

variable {p s k : ℕ}

/-- The tuples fixed by the q-th power map are drawn from a set of at
most q roots of a polynomial of degree q. -/
theorem ncard_fixed_tuples_le (F : Type*) [Field F] [Finite F] (k : ℕ)
    {q : ℕ} (hq : 1 < q) :
    {u : Fin k → F | ∀ a, u a ^ q = u a}.ncard ≤ q ^ k := by
  classical
  let P : F[X] := X ^ q - X
  let r := P.roots.toFinset
  have hr : r.card ≤ q := by
    exact P.roots.toFinset_card_le.trans
      (P.card_roots'.trans_eq (FiniteField.X_pow_card_sub_X_natDegree_eq F hq))
  let S := {u : Fin k → F | ∀ a, u a ^ q = u a}
  have hmem (u : S) (a : Fin k) : u.val a ∈ r := by
    rw [show r = _ from rfl, Multiset.mem_toFinset,
      Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero F hq)]
    simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, u.property a, sub_self]
  let f : S → Fin k → ↥r := fun u a => ⟨u.val a, hmem u a⟩
  have hf : Function.Injective f := by
    intro u v h
    exact Subtype.ext (funext fun a => congrArg Subtype.val (congrFun h a))
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := ↥r),
    Fintype.card_coe] at h
  exact h.trans (Nat.pow_le_pow_left hr _)

/-- If a tuple does not generate the whole field, the finite domain it
generates is a proper subfield. A smaller Frobenius power fixes the tuple. -/
theorem exists_short_period_of_not_generating {F : Type*} [Field F] [Finite F]
    (hp : p.Prime) (hcard : Nat.card F = p ^ s) (u : Fin k → F)
    (hu : Algebra.adjoin ℤ (Set.range u) ≠ ⊤) :
    ∃ j ∈ Finset.Ico 1 s, ∀ a, u a ^ (p ^ j) = u a := by
  classical
  let _ := Fintype.ofFinite F
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP F p := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hcard)
  let S := Algebra.adjoin ℤ (Set.range u)
  have hne : (S : Set F) ≠ Set.univ := fun h => hu (SetLike.coe_injective h)
  let _ := Fintype.ofFinite S
  let _ := Fintype.fieldOfDomain S
  let _ : CharP S p := S.val.toRingHom.charP Subtype.val_injective p
  obtain ⟨j, _, hj⟩ := FiniteField.card S p
  have hlt : (j : ℕ) < s := by
    apply (Nat.pow_lt_pow_iff_right hp.one_lt).mp
    rw [← hj, ← hcard, ← Nat.card_eq_fintype_card]
    exact Set.ncard_lt_card hne
  refine ⟨j, Finset.mem_Ico.mpr ⟨j.property, hlt⟩, fun a => ?_⟩
  let z : S := ⟨u a, Algebra.subset_adjoin (Set.mem_range_self a)⟩
  have hz := congrArg S.val (FiniteField.pow_card z)
  rw [map_pow, hj] at hz
  exact hz

/-- A lower bound on the number of generating k-tuples in a finite field,
written without truncated subtraction. -/
theorem card_generating_tuples_add_short_period (F : Type*) [Field F] [Finite F]
    (k : ℕ) (hp : p.Prime) (hcard : Nat.card F = p ^ s) :
    (p ^ s) ^ k ≤ Nat.card {u : Fin k → F // Algebra.adjoin ℤ (Set.range u) = ⊤} +
      ∑ j ∈ Finset.Ico 1 s, (p ^ j) ^ k := by
  let S := {u : Fin k → F | Algebra.adjoin ℤ (Set.range u) = ⊤}
  let T := fun j : ℕ => {u : Fin k → F | ∀ a, u a ^ (p ^ j) = u a}
  have hsub : Sᶜ ⊆ ⋃ j ∈ Finset.Ico 1 s, T j := by
    intro u hu
    obtain ⟨j, hj, he⟩ := exists_short_period_of_not_generating hp hcard u hu
    exact Set.mem_iUnion₂.mpr ⟨j, hj, he⟩
  have hc := S.ncard_add_ncard_compl
  rw [Nat.card_fun, Nat.card_fin, hcard] at hc
  rw [← hc]
  apply Nat.add_le_add_left
  refine (Set.ncard_le_ncard hsub).trans ((Finset.set_ncard_biUnion_le _ T).trans ?_)
  refine Finset.sum_le_sum fun j hj => ncard_fixed_tuples_le F k ?_
  exact one_lt_pow₀ hp.one_lt (Nat.ne_of_gt (Finset.mem_Ico.mp hj).1)

/-- At most s ring isomorphisms can carry a fixed tuple from a field of
order p^s to another field. All such isomorphisms preserve the prime field. -/
theorem card_ringEquiv_le_degree {F L : Type*} [Field F] [Field L] [Finite F] [Finite L]
    (hp : p.Prime) (hF : Nat.card F = p ^ s) (hL : Nat.card L = p ^ s) :
    Nat.card (F ≃+* L) ≤ s := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite L
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP F p := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hF)
  let _ : CharP L p := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hL)
  let _ := ZMod.algebra F p
  let _ := ZMod.algebra L p
  let f : (F ≃+* L) → (F →ₐ[ZMod p] L) := fun e =>
    { e.toRingHom with
      commutes' := fun x => RingHom.congr_fun (RingHom.ext_zmod
        (e.toRingHom.comp (algebraMap (ZMod p) F)) (algebraMap (ZMod p) L)) x }
  have hf : Function.Injective f := by
    intro e e' he
    exact RingEquiv.ext (fun x => DFunLike.congr_fun he x)
  have hs : Module.finrank (ZMod p) F = s :=
    Nat.pow_right_injective hp.one_lt ((FiniteField.pow_finrank_eq_natCard p F).trans hF)
  exact (Nat.card_le_card_of_injective f hf).trans
    ((card_algHom_le_finrank (ZMod p) F L).trans_eq hs)

section Selection

variable {ι : Type*} [Finite ι] (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Finite (F i)]

private theorem exists_avoiding_tuple (hp : p.Prime) (n : ι → ℕ)
    (hcard : ∀ i, Nat.card (F i) = p ^ n i) (i : ι) (hi : 0 < n i)
    (hcount : n i * Nat.card {j // n j = n i} ≤
      Nat.card {u : Fin k → F i // Algebra.adjoin ℤ (Set.range u) = ⊤})
    (t : Finset ι) (hit : i ∉ t) (v : ∀ j, Fin k → F j) :
    ∃ u : Fin k → F i, Algebra.adjoin ℤ (Set.range u) = ⊤ ∧
      ∀ j ∈ t, ∀ e : F j ≃+* F i, ¬ ∀ a, e (v j a) = u a := by
  classical
  let T := t.filter fun j => n j = n i
  have hT : T.card < Nat.card {j // n j = n i} := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_lt_ncard (t := {j | n j = n i})
    refine ⟨fun j hj => (Finset.mem_filter.mp hj).2, fun h => hit ?_⟩
    exact (Finset.mem_filter.mp (h (show i ∈ {j | n j = n i} from rfl))).1
  let O : ι → Set (Fin k → F i) :=
    fun j => (fun e : F j ≃+* F i => fun a => e (v j a)) '' Set.univ
  have hO (j : ι) (hj : j ∈ T) : (O j).ncard ≤ n i := by
    let _ : Finite (F j ≃+* F i) :=
      Finite.of_injective (fun e : F j ≃+* F i => ⇑e) fun _ _ h => RingEquiv.ext (congrFun h)
    refine (Set.ncard_image_le (s := Set.univ) (f := fun e : F j ≃+* F i =>
      fun a => e (v j a))).trans ?_
    rw [Set.ncard_univ]
    exact card_ringEquiv_le_degree hp
      (by rw [hcard, (Finset.mem_filter.mp hj).2]) (hcard i)
  let S := {u : Fin k → F i | Algebra.adjoin ℤ (Set.range u) = ⊤}
  have hlt : (⋃ j ∈ T, O j).ncard < S.ncard := by
    calc
      _ ≤ ∑ j ∈ T, (O j).ncard := T.set_ncard_biUnion_le O
      _ ≤ ∑ _j ∈ T, n i := Finset.sum_le_sum hO
      _ = n i * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ < n i * Nat.card {j // n j = n i} := Nat.mul_lt_mul_of_pos_left hT hi
      _ ≤ _ := hcount
  have hnot : ¬ S ⊆ ⋃ j ∈ T, O j := fun h => hlt.not_ge (Set.ncard_le_ncard h)
  obtain ⟨u, hu, havoid⟩ := Set.not_subset.mp hnot
  refine ⟨u, hu, fun j hj e he => havoid ?_⟩
  have hji := Nat.pow_right_injective hp.one_lt
    ((hcard j).symm.trans ((Nat.card_congr e.toEquiv).trans (hcard i)))
  exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hji⟩, e, Set.mem_univ _, funext he⟩

/-- Choose tuples greedily, reserving at most one full orbit for each
previously treated field of the same degree. The hypothesis accepts any
lower bound on the number of generating tuples. -/
theorem exists_separated_generating_tuples_of_card (hp : p.Prime) (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hcard : ∀ i, Nat.card (F i) = p ^ n i)
    (hcount : ∀ i, n i * Nat.card {j // n j = n i} ≤
      Nat.card {u : Fin k → F i // Algebra.adjoin ℤ (Set.range u) = ⊤}) :
    ∃ v : ∀ i, Fin k → F i, (∀ i, Algebra.adjoin ℤ (Set.range (v i)) = ⊤) ∧
      ∀ i j, i ≠ j → ∀ e : F i ≃+* F j, ¬ ∀ a, e (v i a) = v j a := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (t : Finset ι) : ∃ v : ∀ i, Fin k → F i,
      (∀ i ∈ t, Algebra.adjoin ℤ (Set.range (v i)) = ⊤) ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ e : F i ≃+* F j, ¬ ∀ a, e (v i a) = v j a := by
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0, by simp, by simp⟩
    | @insert i t hi ih =>
      obtain ⟨v, hv, hsep⟩ := ih
      obtain ⟨u, hu, havoid⟩ :=
        exists_avoiding_tuple F hp n hcard i (hn i) (hcount i) t hi v
      refine ⟨Function.update v i u, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [Function.update_self]
          exact hu
        · rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
          exact hv j hj
      · intro j hj l hl hjl e
        by_cases hji : j = i
        · subst j
          have hlt := (Finset.mem_insert.mp hl).resolve_left hjl.symm
          rw [Function.update_self, Function.update_of_ne hjl.symm]
          intro he
          exact havoid l hlt e.symm (fun a => e.symm_apply_eq.mpr (he a).symm)
        have hjt := (Finset.mem_insert.mp hj).resolve_left hji
        rw [Function.update_of_ne hji]
        by_cases hli : l = i
        · subst l
          rw [Function.update_self]
          exact havoid j hjt e
        · rw [Function.update_of_ne hli]
          exact hsep j hjt l ((Finset.mem_insert.mp hl).resolve_left hli) hjl e
  obtain ⟨v, hv, hsep⟩ := aux Finset.univ
  exact ⟨v, fun i => hv i (Finset.mem_univ _),
    fun i j => hsep i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

/-- A sufficient numerical condition for assigning pairwise nonisomorphic
generating tuples. It need only be checked at degrees which occur. -/
theorem exists_separated_generating_tuples (hp : p.Prime) (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hcard : ∀ i, Nat.card (F i) = p ^ n i)
    (hcount : ∀ i, n i * Nat.card {j // n j = n i} +
      ∑ j ∈ Finset.Ico 1 (n i), (p ^ j) ^ k ≤ (p ^ n i) ^ k) :
    ∃ v : ∀ i, Fin k → F i, (∀ i, Algebra.adjoin ℤ (Set.range (v i)) = ⊤) ∧
      ∀ i j, i ≠ j → ∀ e : F i ≃+* F j, ¬ ∀ a, e (v i a) = v j a := by
  apply exists_separated_generating_tuples_of_card F hp n hn hcard
  intro i
  exact Nat.le_of_add_le_add_right
    ((hcount i).trans (card_generating_tuples_add_short_period (F i) k hp (hcard i)))

end Selection

end RSFBase
