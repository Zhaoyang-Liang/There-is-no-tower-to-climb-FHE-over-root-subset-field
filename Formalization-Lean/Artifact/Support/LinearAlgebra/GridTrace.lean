import Artifact.Support.LinearAlgebra.GridProductCost

/-! # Serial field-operation traces

A trace records the resulting value, scalar work, and peak temporary storage
in field elements. Bind adds work and reuses temporary storage. Values passed
between calls are views into the caller's buffers, whose sizes are reserved
outside the call. Scalar registers are reserved by the enclosing primitive.

Array indexing, iteration and duplicate elimination on integer addresses are
free. The model excludes index tables, transform-plan preparation, bit costs
and the representation of pure functions by the Lean runtime. A tabulation
writes one distinct location per iteration. Each iteration may finish before
the next one starts.
-/

noncomputable section
namespace RSFBase.GridTrace

variable {α β ι D K : Type*} {w s u v : ℕ}

/-- The cost semantics of a serial computation using caller-owned buffers. -/
structure Run (α : Type*) where
  result : α
  work : ℕ
  peak : ℕ

def done (a : α) : Run α := ⟨a, 0, 0⟩

def Run.bind (q : Run α) (f : α → Run β) : Run β :=
  let t := f q.result
  ⟨t.result, q.work + t.work, max q.peak t.peak⟩

/-- A reindexing that leaves the underlying storage in place. -/
def Run.view (q : Run α) (f : α → β) : Run β :=
  ⟨f q.result, q.work, q.peak⟩

/-- Reserve a local buffer for the duration of the computation. -/
def Run.frame (t : ℕ) (q : Run α) : Run α := ⟨q.result, q.work, t + q.peak⟩

structure Meets (q : Run α) (a : α) (work peak : ℕ) : Prop where
  result : q.result = a
  steps : q.work ≤ work
  space : q.peak ≤ peak

variable {q : Run α} {a : α}

theorem Meets.weaken (h : Meets q a w s) (hw : w ≤ u) (hs : s ≤ v) : Meets q a u v :=
  ⟨h.result, h.steps.trans hw, h.space.trans hs⟩

theorem Meets.bind (h : Meets q a w s) {f : α → Run β} {b : β} (hf : Meets (f a) b u v) :
    Meets (q.bind f) b (w + u) (max s v) := by
  simp only [Run.bind, h.result]
  exact ⟨hf.result, Nat.add_le_add h.steps hf.steps, max_le_max h.space hf.space⟩

theorem Meets.next (h : Meets q a w s) {f : α → Run β} {b : β} (hf : Meets (f a) b u s) :
    Meets (q.bind f) b (w + u) s := by
  simpa only [max_self] using h.bind hf

theorem Meets.view (h : Meets q a w s) (f : α → β) : Meets (q.view f) (f a) w s :=
  ⟨congrArg f h.result, h.steps, h.space⟩

theorem Meets.frame (h : Meets q a w s) (t : ℕ) : Meets (q.frame t) a w (t + s) :=
  ⟨h.result, h.steps, Nat.add_le_add_left h.space _⟩

/-- Execute the entries from right to left in the same storage. -/
def loop (l : List ι) (step : ι → α → Run α) (a : α) : Run α :=
  l.foldr (fun i q => q.bind (step i)) (done a)

theorem loop_meets {step : ι → α → Run α} {f : ι → α → α}
    (h : ∀ i x, Meets (step i x) (f i x) w s) (l : List ι) (a : α) :
    Meets (loop l step a) (l.foldr f a) (l.length * w) s := by
  induction l with
  | nil => exact ⟨rfl, by simp [loop, done], Nat.zero_le _⟩
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul]
    exact ih.next (f := step i) (h _ _)

/-- Reading a field element costs one transfer. -/
def read (x : ι → K) (i : ι) : Run K := ⟨x i, 1, 0⟩

/-- Writing a field element changes the indicated location only. -/
def write [DecidableEq ι] (x : ι → K) (i : ι) (a : K) : Run (ι → K) :=
  ⟨Function.update x i a, 1, 0⟩

def add [Add K] (a b : K) : Run K := ⟨a + b, 1, 0⟩
def sub [Sub K] (a b : K) : Run K := ⟨a - b, 1, 0⟩
def mul [Mul K] (a b : K) : Run K := ⟨a * b, 1, 0⟩
def neg [Neg K] (a : K) : Run K := ⟨-a, 1, 0⟩

/-- Evaluate each cell once and store its result. Different indices write
different cells, and the transient workspace is reused. -/
def tabulate [Fintype ι] (f : ι → Run K) : Run (ι → K) :=
  ⟨fun i => (f i).result, ∑ i, ((f i).work + 1), Finset.univ.sup (fun i => (f i).peak)⟩

theorem tabulate_meets [Fintype ι] {f : ι → Run K} {g : ι → K}
    (h : ∀ i, Meets (f i) (g i) w s) :
    Meets (tabulate f) g (Nat.card ι * (w + 1)) s := by
  refine ⟨funext fun i => (h i).result, ?_, ?_⟩
  · calc
      _ ≤ ∑ _i : ι, (w + 1) :=
        Finset.sum_le_sum fun i _ => Nat.add_le_add_right (h i).steps _
      _ = _ := by simp [Nat.card_eq_fintype_card]
  · exact Finset.sup_le fun i _ => (h i).space

/-- Write one zero in each grid cell. -/
def zeroFill [Fintype ι] [Zero K] : Run (ι → K) := tabulate (fun _ => done 0)

theorem zeroFill_meets [Fintype ι] [Zero K] :
    Meets (zeroFill : Run (ι → K)) 0 (Nat.card ι) 0 := by
  have h (i : ι) : Meets (done (0 : K)) ((0 : ι → K) i) 0 0 := ⟨rfl, le_rfl, le_rfl⟩
  simpa only [zeroFill, Nat.zero_add, Nat.mul_one] using tabulate_meets (f := fun _ => done 0) h

section Scatter

variable [Fintype ι] [DecidableEq D]

/-- The distinct integer addresses to be written. -/
def targets (addr : ι → D) : Finset D := Finset.univ.image addr

theorem targets_card_le (addr : ι → D) : (targets addr).card ≤ Nat.card ι := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_image_le

private theorem target_preimage (addr : ι → D) (j : ↥(targets addr)) :
    ∃ i, addr i = j.val := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
  exact ⟨i, hi⟩

/-- Precompute one source per address. If several inputs have the same
address, only one source is read and the destination is written once. -/
def scatter (addr : ι → D) (get : ι → Run K) (x : D → K) : Run (D → K) :=
  let f := fun j : ↥(targets addr) => get (target_preimage addr j).choose
  (tabulate f).view fun y d => if h : d ∈ targets addr then y ⟨d, h⟩ else x d

theorem scatter_meets (addr : ι → D) (get : ι → Run K) (x y : D → K)
    (hget : ∀ i, Meets (get i) (y (addr i)) w s)
    (hmiss : ∀ d, (∀ i, addr i ≠ d) → y d = x d) :
    Meets (scatter addr get x) y (Nat.card ι * (w + 1)) s := by
  let f := fun j : ↥(targets addr) => get (target_preimage addr j).choose
  have hf (j : ↥(targets addr)) : Meets (f j) (y j) w s := by
    have hg := hget (target_preimage addr j).choose
    rw [(target_preimage addr j).choose_spec] at hg
    exact hg
  have ht := tabulate_meets (f := f) (g := fun j : ↥(targets addr) => y j) hf
  have hc : Nat.card ↥(targets addr) ≤ Nat.card ι := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact targets_card_le _
  refine ⟨?_, ht.steps.trans (Nat.mul_le_mul_right _ hc), ht.space⟩
  funext d
  by_cases hd : d ∈ targets addr
  · simp only [scatter, Run.view, dite_eq_left hd]
    exact congrFun ht.result ⟨d, hd⟩
  · simp only [scatter, Run.view, dite_eq_right hd]
    exact (hmiss d fun i hi => hd (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)).symm

end Scatter
end RSFBase.GridTrace
