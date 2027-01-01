import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite

/-! # Uniform straight-line programs using scalar addition and subtraction

An available quantity is a function on the entire input space. Each step
chooses two available quantities and appends their sum or difference, leaving
all earlier quantities available. The same finite sequence works for every
input. Reordering and copying are free, and zero is available initially.
-/

namespace RSFBase

namespace AddCost

/-- A derivation of length n records a straight-line program from S to T.
The step certifies a single addition or subtraction and retains its operands. -/
inductive Program {V : Type*} [AddCommGroup V] (S : Set V) : ℕ → Set V → Prop
  | start : Program S 0 S
  | step {n : ℕ} {T : Set V} {a b c : V} (prev : Program S n T)
      (ha : a ∈ T) (hb : b ∈ T) (hc : c = a + b ∨ c = a - b) :
      Program S (n + 1) (insert c T)

variable {V : Type*} [AddCommGroup V] {S T U W : Set V} {n m : ℕ}

theorem Program.subset (h : Program S n T) : S ⊆ T := by
  induction h with
  | start => exact Set.Subset.rfl
  | step _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- The second program can use any subset of the quantities retained by
the first program, including previously computed intermediate values. -/
theorem Program.append (h : Program S n T) (g : Program U m W) (hu : U ⊆ T) :
    ∃ Z, Program S (n + m) Z ∧ W ⊆ Z := by
  induction g with
  | start => exact ⟨T, h, hu⟩
  | @step l D a b c _ ha hb hc ih =>
    obtain ⟨Z, hz, hd⟩ := ih
    exact ⟨insert c Z, hz.step (hd ha) (hd hb) hc, Set.insert_subset_insert hd⟩

/-- Initially one may use zero or any input coordinate. -/
def Input {X R I : Type*} [AddCommGroup R] (u : I → X → R) (a : X → R) : Prop :=
  a = 0 ∨ ∃ i, a = u i

/-- An operand of a recurrence can also come from a strictly earlier output. -/
def Earlier {X R I J : Type*} [AddCommGroup R] (u : I → X → R) (v : J → X → R)
    (rank : J → ℕ) (j : J) (a : X → R) : Prop :=
  Input u a ∨ ∃ k, rank k < rank j ∧ a = v k

end AddCost

/-- A uniform program with at most n scalar additions or subtractions
suffices to produce all the outputs v from the inputs u and zero. -/
def AddCost {X R I J : Type*} [AddCommGroup R] (n : ℕ) (u : I → X → R) (v : J → X → R) : Prop :=
  ∃ (l : ℕ) (T : Set (X → R)), l ≤ n ∧ AddCost.Program {a | AddCost.Input u a} l T ∧
    ∀ j, v j ∈ T

namespace AddCost

variable {X R I J K : Type*} [AddCommGroup R] {n m : ℕ}
    {u : I → X → R} {v : J → X → R} {w : K → X → R}

/-- Enlarging the allowed number of operations is harmless. -/
theorem weaken (h : AddCost n u v) (hle : n ≤ m) : AddCost m u v := by
  obtain ⟨l, T, hl, hp, hv⟩ := h
  exact ⟨l, T, hl.trans hle, hp, hv⟩

/-- Composition of two uniform computations. -/
theorem trans (h : AddCost n u v) (g : AddCost m v w) : AddCost (n + m) u w := by
  obtain ⟨l, T, hl, hp, hv⟩ := h
  obtain ⟨k, W, hk, hq, hw⟩ := g
  have hs : {a | Input v a} ⊆ T := by
    rintro a (rfl | ⟨j, rfl⟩)
    · exact hp.subset (Or.inl rfl)
    · exact hv j
  obtain ⟨Z, hz, hW⟩ := hp.append hq hs
  exact ⟨l + k, Z, Nat.add_le_add hl hk, hz, fun i => hW (hw i)⟩

/-- Copies, arbitrary reindexing, and zero outputs have zero cost. -/
theorem copy (h : ∀ j, v j = 0 ∨ ∃ i, v j = u i) : AddCost 0 u v :=
  ⟨0, _, le_rfl, Program.start, h⟩

/-- A recurrence with two operands per output is executable in nondecreasing
rank, with exactly one operation per output. Equal ranks are allowed. -/
theorem recurrence [Finite J] (rank : J → ℕ)
    (h : ∀ j, ∃ a b : X → R, Earlier u v rank j a ∧ Earlier u v rank j b ∧
      (v j = a + b ∨ v j = a - b)) : AddCost (Nat.card J) u v := by
  classical
  let _ := Fintype.ofFinite J
  have aux : ∀ s : Finset J, (∀ j ∈ s, ∀ k, rank k < rank j → k ∈ s) →
      ∃ T, Program {a | Input u a} s.card T ∧ ∀ j ∈ s, v j ∈ T := by
    intro s
    induction s using Finset.induction_on_max_value rank with
    | empty =>
      intro _
      exact ⟨_, Program.start, by simp⟩
    | insert j s hj hmax ih =>
      intro hdown
      have hprev : ∀ i ∈ s, ∀ k, rank k < rank i → k ∈ s := by
        intro i hi k hk
        have hks := hdown i (Finset.mem_insert_of_mem hi) k hk
        exact (Finset.mem_insert.mp hks).resolve_left (ne_of_apply_ne rank ((hk.trans_le
          (hmax i hi)).ne))
      obtain ⟨T, hp, ht⟩ := ih hprev
      have hmem : ∀ a, Earlier u v rank j a → a ∈ T := by
        rintro a (ha | ⟨k, hk, rfl⟩)
        · exact hp.subset ha
        · have hks := hdown j (Finset.mem_insert_self _ _) k hk
          exact ht k ((Finset.mem_insert.mp hks).resolve_left (ne_of_apply_ne rank hk.ne))
      obtain ⟨a, b, ha, hb, hc⟩ := h j
      rw [Finset.card_insert_of_notMem hj]
      refine ⟨insert (v j) T, hp.step (hmem a ha) (hmem b hb) hc, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (ht i hi)
  obtain ⟨T, hp, ht⟩ := aux Finset.univ (by simp)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact ⟨_, T, le_rfl, hp, fun j => ht j (Finset.mem_univ _)⟩

/-- Independent outputs each needing at most one operation. -/
theorem one_per_output [Finite J]
    (h : ∀ j, ∃ a b : X → R, Input u a ∧ Input u b ∧
      (v j = a + b ∨ v j = a - b)) : AddCost (Nat.card J) u v := by
  apply recurrence (fun _ => 0)
  intro j
  obtain ⟨a, b, ha, hb, hc⟩ := h j
  exact ⟨a, b, Or.inl ha, Or.inl hb, hc⟩

end AddCost
end RSFBase

namespace RSFBase.AddCost

/-- Transport all operations by an additive map. -/
theorem Program.map {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {S T : Set V} {n : ℕ} (h : Program S n T) (f : V →+ W) :
    Program (f '' S) n (f '' T) := by
  induction h with
  | start => exact Program.start
  | @step l D a b c _ ha hb hc ih =>
    rw [Set.image_insert_eq]
    apply ih.step (Set.mem_image_of_mem f ha) (Set.mem_image_of_mem f hb)
    rcases hc with rfl | rfl
    · exact Or.inl (map_add f _ _)
    · exact Or.inr (map_sub f _ _)

variable {X Y R I J : Type*} [AddCommGroup R] {n : ℕ} {u : I → X → R} {v : J → X → R}

/-- Feeding a different family of inputs into a program preserves its cost. -/
theorem precomp (h : AddCost n u v) (g : Y → X) :
    AddCost n (fun i => u i ∘ g) (fun j => v j ∘ g) := by
  let f : (X → R) →+ (Y → R) :=
    { toFun := fun a => a ∘ g
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hin : f '' {a | Input u a} = {a | Input (fun i => u i ∘ g) a} := by
    ext a
    constructor
    · rintro ⟨b, (rfl | ⟨i, rfl⟩), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨u i, Or.inr ⟨i, rfl⟩, rfl⟩
  obtain ⟨l, T, hl, hp, hv⟩ := h
  have h' := hp.map f
  rw [hin] at h'
  exact ⟨l, f '' T, hl, h', fun j => Set.mem_image_of_mem f (hv j)⟩

/-- The inputs remain available alongside every output. -/
theorem retain (h : AddCost n u v) : AddCost n u (Sum.elim u v) := by
  obtain ⟨l, T, hl, hp, hv⟩ := h
  refine ⟨l, T, hl, hp, ?_⟩
  rintro (i | j)
  · exact hp.subset (Or.inr ⟨i, rfl⟩)
  · exact hv j

/-- Signed copies cost at most one subtraction per output. -/
theorem signed_copy [Finite J] (h : ∀ j, v j = 0 ∨ ∃ i, v j = u i ∨ v j = -u i) :
    AddCost (Nat.card J) u v := by
  apply one_per_output
  intro j
  rcases h j with hz | ⟨i, hp | hn⟩
  · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, Or.inl (by rw [hz, add_zero])⟩
  · exact ⟨u i, 0, Or.inr ⟨i, rfl⟩, Or.inl rfl, Or.inl (by rw [hp, add_zero])⟩
  · exact ⟨0, u i, Or.inl rfl, Or.inr ⟨i, rfl⟩, Or.inr (by rw [hn, zero_sub])⟩

/-- Negating each input once also suffices for arbitrarily many signed copies. -/
theorem signed_copy_of_inputs [Finite I] (h : ∀ j, v j = 0 ∨ ∃ i, v j = u i ∨ v j = -u i) :
    AddCost (Nat.card I) u v := by
  have hn : AddCost (Nat.card I) u (fun i => -u i) :=
    signed_copy fun i => Or.inr ⟨i, Or.inr rfl⟩
  apply hn.retain.trans (m := 0)
  apply copy
  intro j
  rcases h j with hz | ⟨i, hp | hm⟩
  · exact Or.inl hz
  · exact Or.inr ⟨Sum.inl i, hp⟩
  · exact Or.inr ⟨Sum.inr i, hm⟩

end RSFBase.AddCost
