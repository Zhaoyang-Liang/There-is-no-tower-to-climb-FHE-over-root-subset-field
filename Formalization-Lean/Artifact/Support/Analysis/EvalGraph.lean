import Artifact.Support.Analysis.EvalScale

/-! # Evaluation of the scaled affine and signed-product graph -/

namespace RSFBase.EvalScale

/-- The four operations used by the graph. No algebraic laws are required. -/
structure Ops (α : Type) where
  zero : α
  add : α → α → α
  neg : α → α
  mul : α → α → α

variable {α β : Type}

private def initial (ops : Ops α) (one input : α) : ℕ → α
  | 0 => one
  | 1 => input
  | _ => ops.zero

private def addOptional (ops : Ops α) (v : α) (table : ℕ → α) : Option ℕ → α
  | none => v
  | some i => ops.add v (table i)

private def step (ops : Ops α) (coeff wire : ℕ → α) : Op → ℕ → α
  | .affine dst _ terms anchor =>
    let v := terms.foldl (fun s t => ops.add s (ops.mul (coeff t.2) (wire t.1))) ops.zero
    Function.update wire dst (addOptional ops v wire anchor)
  | .dot dst _ terms post sub =>
    let v := terms.foldl (fun s t =>
      let p := ops.mul (wire t.1) (wire t.2.1)
      ops.add s (if t.2.2 then ops.neg p else p)) ops.zero
    -- A subtraction weight already includes its sign.
    Function.update wire dst (addOptional ops (addOptional ops v wire post) coeff sub)

/-- Read wire 23 after processing the graph in order. The initial value supplied
to wire 1 includes the input scaling. Scale levels are accounted for in `coeff`. -/
def run (ops : Ops α) (graph : List Op) (coeff : ℕ → α) (one input : α) : α :=
  (graph.foldl (step ops coeff) (initial ops one input)) 23

noncomputable def complexOps : Ops ℂ := ⟨0, (· + ·), Neg.neg, (· * ·)⟩

/-- Complex value of the fitted graph before the subsequent squarings. -/
noncomputable def Input.value (a : Input) (y : ℂ) : ℂ :=
  run complexOps a.graph (fun i => (a.effective i : ℂ)) 1 (2 * y)

private theorem foldl_rel {A B ι : Type} (R : A → B → Prop) (f : A → ι → A) (g : B → ι → B)
    (hf : ∀ x y, R x y → ∀ t, R (f x t) (g y t))
    (xs : List ι) (x : A) (y : B) (hxy : R x y) :
    R (xs.foldl f x) (xs.foldl g y) := by
  induction xs generalizing x y with
  | nil => exact hxy
  | cons t ts ih => exact ih _ _ (hf x y hxy t)

private theorem update_rel (R : α → β → Prop) {f : ℕ → α} {g : ℕ → β}
    (h : ∀ i, R (f i) (g i)) (dst : ℕ) {x : α} {y : β} (hxy : R x y) :
    ∀ i, R (Function.update f dst x i) (Function.update g dst y i) := by
  intro i
  by_cases hi : i = dst
  · subst i
    simpa only [Function.update_self] using hxy
  · simpa only [Function.update_of_ne hi] using h i

/-- Any relation respected by the operations, weights and two initial wires
holds between the two outputs of the same graph. -/
theorem run_rel (ops : Ops α) (ops' : Ops β) (R : α → β → Prop) (graph : List Op)
    {coeff : ℕ → α} {coeff' : ℕ → β} {one : α} {one' : β} {input : α} {input' : β}
    (hzero : R ops.zero ops'.zero)
    (hadd : ∀ ⦃x x' y y'⦄, R x x' → R y y' → R (ops.add x y) (ops'.add x' y'))
    (hneg : ∀ ⦃x x'⦄, R x x' → R (ops.neg x) (ops'.neg x'))
    (hmul : ∀ ⦃x x' y y'⦄, R x x' → R y y' → R (ops.mul x y) (ops'.mul x' y'))
    (hcoeff : ∀ i, R (coeff i) (coeff' i)) (hone : R one one') (hinput : R input input') :
    R (run ops graph coeff one input) (run ops' graph coeff' one' input') := by
  have hopt : ∀ {f : ℕ → α} {g : ℕ → β}, (∀ i, R (f i) (g i)) → ∀ o {x y},
      R x y → R (addOptional ops x f o) (addOptional ops' y g o) := by
    intro f g h o x y hxy
    cases o with
    | none => exact hxy
    | some i => exact hadd hxy (h i)
  have hinit : ∀ i, R (initial ops one input i) (initial ops' one' input' i) := by
    rintro (_ | _ | n)
    · exact hone
    · exact hinput
    · exact hzero
  unfold run
  refine foldl_rel (fun f g => ∀ i, R (f i) (g i)) (step ops coeff) (step ops' coeff')
    ?_ graph _ _ hinit 23
  intro f g h op
  cases op with
  | affine dst _ terms anchor =>
    simp only [step]
    refine update_rel R h dst (hopt h anchor (foldl_rel R _ _ ?_ terms _ _ hzero))
    intro x y hxy t
    exact hadd hxy (hmul (hcoeff t.2) (h t.1))
  | dot dst _ terms post sub =>
    simp only [step]
    refine update_rel R h dst (hopt hcoeff sub (hopt h post (foldl_rel R _ _ ?_ terms _ _ hzero)))
    rintro x y hxy ⟨i, j, s⟩
    cases s with
    | false => exact hadd hxy (hmul (h i) (h j))
    | true => exact hadd hxy (hneg (hmul (h i) (h j)))

open scoped ComplexConjugate

/-- Real effective weights ensure that evaluating a conjugate input gives
the conjugate output, for every schedule of the affine and product graph. -/
theorem Input.conj_value (a : Input) (z : ℂ) : conj (a.value z) = a.value (conj z) := by
  unfold Input.value
  refine run_rel complexOps complexOps (fun u v => conj u = v) a.graph ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact map_zero _
  · intro x x' y y' hx hy
    exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  · intro x x' hx
    exact (map_neg _ x).trans (congrArg Neg.neg hx)
  · intro x x' y y' hx hy
    exact (map_mul _ x y).trans (congrArg₂ (· * ·) hx hy)
  · exact fun i => Complex.conj_ofReal _
  · exact map_one _
  · simp only [map_mul, map_ofNat]

end RSFBase.EvalScale
