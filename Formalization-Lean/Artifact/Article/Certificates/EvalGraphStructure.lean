import Artifact.Article.Certificates.EvalData
import Artifact.Article.Certificates.EvalCircuit

/-! # Relating concrete coefficient tables to the three polynomial schedules

The public graphs list extra wires for affine forms. The abstract schedules
place those forms directly inside the product groups. We check the source
levels against the preceding graph, then inline the auxiliary wires to
compare both descriptions. Only independent gate order and the order of
terms within a fitted form are ignored.
-/

namespace RSF.EvalData
open RSFBase.EvalScale RSFBase.FusedCircuit EvalCircuit

namespace Graph

def dst : Op → ℕ
  | .affine d .. | .dot d .. => d

def level : Op → ℕ
  | .affine _ h .. | .dot _ h .. => h

def scalarIds : Op → List ℕ
  | .affine _ _ ts _ => ts.map Prod.snd
  | .dot _ _ _ _ sub => sub.toList

def products : Op → List (ℕ × ℕ × Bool)
  | .affine .. => []
  | .dot _ _ ts .. => ts

def groupSizes (g : List Op) : List ℕ :=
  g.filterMap (fun o => if (products o).isEmpty then none else some (products o).length)

def graphCost (g : List Op) : Cost :=
  ⟨(groupSizes g).sum, (groupSizes g).length, (g.map level).foldr max 0⟩

abbrev Levels := List (ℕ × ℕ)

/-- Wire zero is the constant with unit scale. Every other source must
already have been assigned its advertised level strictly below h. -/
def affineSource (ws : List Weight) (ds : Levels) (h : ℕ) (t : ℕ × ℕ) : Bool :=
  match ws[t.2]? with
  | some (.affine r none _) => r == h && t.1 == 0
  | some (.affine r (some j) _) =>
    r == h && decide (j < h) && ds.lookup t.1 == some j
  | _ => false

def sameLevel (ds : Levels) (h : ℕ) : Option ℕ → Bool
  | none => true
  | some i => ds.lookup i == some h

def inputsValid (ws : List Weight) (ds : Levels) : Op → Bool
  | .affine _ h ts anchor =>
    !ts.isEmpty && ts.all (affineSource ws ds h) && sameLevel ds h anchor
  | .dot _ h ts post sub =>
    !ts.isEmpty &&
    ts.all (fun t => ds.lookup t.1 == some (h - 1) && ds.lookup t.2.1 == some (h - 1)) &&
    sameLevel ds h post &&
    match sub with
    | none => true
    | some i => post.isNone && ws[i]? == some (.negativeTwo h)

/-- Traverse the original graph in order, enforcing single assignment,
valid input levels, and final output wire 23 at level 7. -/
def levelsValid (ws : List Weight) (ds : Levels) : List Op → Bool
  | [] => ds.lookup 23 == some 7
  | o :: os =>
    dst o != 0 && (ds.lookup (dst o)).isNone &&
    decide (0 < level o) && decide (level o ≤ 7) && inputsValid ws ds o &&
    levelsValid ws ((dst o, level o) :: ds) os

def affineOutputs (g : List Op) : List ℕ := g.filterMap fun
  | .affine d .. => some d
  | .dot .. => none

def dotInputs : Op → List ℕ
  | .affine .. => []
  | .dot _ _ ts post _ => ts.flatMap (fun t => [t.1, t.2.1]) ++ post.toList

def usedAffines (g : List Op) : List ℕ :=
  (g.flatMap dotInputs).filter (affineOutputs g).contains

/-- An affine form records its fitted input slots (0 is the constant)
and its optional unscaled addend. Numerical values are left out. -/
inductive Form
  | wire (w : ℕ)
  | fit (src : List ℕ) (anchor : Option ℕ)
  | zero
  | negativeTwo
  | unsupported
  deriving DecidableEq

structure Group where
  out : ℕ
  depth : ℕ
  correction : Form
  terms : List (Form × Form × Bool)
  deriving DecidableEq

def sortGroups := List.insertionSort (fun a b : Group => a.out ≤ b.out)

def fitted (src : List ℕ) (anchor : Option ℕ) : Form :=
  .fit (src.insertionSort (· ≤ ·)) anchor

def readForm (fs : List (ℕ × Form)) (w : ℕ) : Form :=
  (fs.lookup w).getD (.wire w)

def readGroup (fs : List (ℕ × Form)) : Op → Option Group
  | .affine .. => none
  | .dot d h ts post sub =>
    let bias := match post, sub with
      | some i, _ => readForm fs i
      | none, some _ => Form.negativeTwo
      | none, none => Form.zero
    some ⟨d, h, bias, ts.map (fun t => (readForm fs t.1, readForm fs t.2.1, t.2.2))⟩

/-- Inline the fitted forms in the grouped products of the data file. -/
def graphGroups (g : List Op) : List Group :=
  let fs := g.filterMap fun
    | .affine d _ ts anchor => some (d, fitted (ts.map Prod.fst) anchor)
    | .dot .. => none
  sortGroups (g.filterMap (readGroup fs))

def number : Wire → ℕ
  | .d1 => 1 | .d2 => 2 | .d4 => 4 | .d8 => 8
  | .d16 => 16 | .d32 => 32 | .d64 => 64
  | .b1 => 5 | .b2 => 9 | .b3 => 17
  | .A1 => 20 | .A2 => 21 | .A3 => 22 | .F => 23
  | .sq1 => 24 | .sq2 => 25 | .sq3 => 26 | .sq4 => 27 | .sq5 => 28 | .out => 29

def sources (c : Bool) (ws : List Wire) : List ℕ :=
  (if c then [0] else []) ++ ws.map number

def fromExpr : Expr → Form
  | .wire w => .wire (number w)
  | .const z => if z == 0 then .zero else if z == -2 then .negativeTwo else .unsupported
  | .fit _ c ws => fitted (sources c ws) none
  | .add (.wire w) (.fit _ c ws) => fitted (sources c ws) (some (number w))
  | .add (.wire w) (.const z) => if z == 0 then .wire (number w) else .unsupported
  | _ => .unsupported

def fromProduct : Expr × Expr → Form × Form × Bool
  | (.neg a, b) => (fromExpr a, fromExpr b, true)
  | (a, b) => (fromExpr a, fromExpr b, false)

/-- Compare by output wire. The numerical graphs compute d₆₄ before
A₁ and A₂, which depend only on other wires. -/
def coreGroups (v : Variant) : List Group :=
  sortGroups ((core v).map fun g =>
    ⟨number g.out, wireDepth (core v) g.out, fromExpr g.bias, g.products.map fromProduct⟩)

end Graph
open Graph

/-- A certificate links each graph to the corresponding core of L55.
All affine wires are used exactly once, including each post-correction. -/
structure MatchesCore (a : Input) (v : Variant) : Prop where
  levels : levelsValid a.weights [(1, 0)] a.graph = true
  ids : a.graph.flatMap scalarIds = List.range a.weights.length
  approxLength : a.approxValues.length = a.weights.length
  forms : (affineOutputs a.graph).length = numForms v
  uses : (usedAffines a.graph).insertionSort (· ≤ ·) =
    (affineOutputs a.graph).insertionSort (· ≤ ·)
  groups : graphGroups a.graph = coreGroups v
  cost_eq : graphCost a.graph = cost (core v)

namespace MatchesCore
variable {a : Input} {v : Variant} (h : MatchesCore a v)
include h

theorem count_scalar (i : ℕ) :
    (a.graph.flatMap scalarIds).count i = if i < a.weights.length then 1 else 0 := by
  rw [h.ids, List.count_range]

theorem coreCost : graphCost a.graph = ⟨18, 13, 7⟩ :=
  h.cost_eq.trans (core_cost v)

/-- No referenced coefficient uses either table's out-of-bounds default. -/
theorem lookup {i : ℕ} (hi : i ∈ a.graph.flatMap scalarIds) :
    ∃ (w : Weight) (z : ℤ), a.weights[i]? = some w ∧ a.approxValues[i]? = some z ∧
      a.effective i = w.effective a.schedule ∧ a.approx i = z := by
  rw [h.ids, List.mem_range] at hi
  have hz : i < a.approxValues.length := h.approxLength.symm ▸ hi
  refine ⟨a.weights[i], a.approxValues[i], List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hz, ?_, ?_⟩
  · rw [Input.effective, List.getElem?_eq_getElem hi]
    rfl
  · rw [Input.approx, List.getElem?_eq_getElem hz]
    rfl

end MatchesCore

theorem rs64_matches : MatchesCore rs64 .forms24 := by
  constructor <;> decide +kernel

theorem rs74_matches : MatchesCore rs74 .forms22 := by
  constructor <;> decide +kernel

theorem j850_matches : MatchesCore j850 .forms23 := by
  constructor <;> decide +kernel

/-- The ten-level case reuses the same graph and input numerators as rs74. -/
theorem rs10_matches : MatchesCore rs10 .forms22 where
  levels := rs74_matches.levels
  ids := rs74_matches.ids
  approxLength := by decide +kernel
  forms := rs74_matches.forms
  uses := rs74_matches.uses
  groups := rs74_matches.groups
  cost_eq := rs74_matches.cost_eq

end RSF.EvalData
