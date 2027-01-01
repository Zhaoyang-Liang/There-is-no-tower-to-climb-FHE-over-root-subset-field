import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial circuits with fused products

A gate writes a fresh value computed as an affine term plus a sum of
products of affine expressions. Affine combinations are free in the
multiplicative model. Each nonempty product group has one relinearization.
The same syntax supports evaluation over polynomials, degree bounds, and
the length of the longest path of products.
-/

noncomputable section
namespace RSFBase
namespace FusedCircuit
open Polynomial

variable {W K R : Type*} [CommRing R]

/-- A fitted form has a key, an optional constant term, and a list of source wires. -/
inductive Affine (W K : Type*) where
  | const (z : ℤ)
  | wire (x : W)
  | neg (a : Affine W K)
  | add (a b : Affine W K)
  | fit (key : K) (affine : Bool) (src : List W)

/-- For each key, none indexes the constant term and some w the coefficient of w. -/
abbrev Weights (W K R : Type*) := K → Option W → R

namespace Affine

def inputs : Affine W K → List W
  | const _ => []
  | wire w => [w]
  | neg a => a.inputs
  | add a b => a.inputs ++ b.inputs
  | fit _ _ ws => ws

def keys : Affine W K → List K
  | const _ | wire _ => []
  | neg a => a.keys
  | add a b => a.keys ++ b.keys
  | fit k _ _ => [k]

/-- Evaluate an affine expression at polynomials already stored on the wires. -/
def value (c : Weights W K R) (v : W → R[X]) : Affine W K → R[X]
  | const z => C (z : R)
  | wire w => v w
  | neg a => -(a.value c v)
  | add a b => a.value c v + b.value c v
  | fit k affine ws =>
    ws.foldr (fun w acc => C (c k (some w)) * v w + acc)
      (if affine then C (c k none) else 0)

/-- Affine operations take the maximum bound of all their inputs. -/
def bound (d : W → ℕ) : Affine W K → ℕ
  | const _ => 0
  | wire w => d w
  | neg a => a.bound d
  | add a b => max (a.bound d) (b.bound d)
  | fit _ _ ws => ws.foldr (fun w acc => max (d w) acc) 0

theorem natDegree_value_le (a : Affine W K) (c : Weights W K R) {v : W → R[X]} {d : W → ℕ}
    (hv : ∀ w, (v w).natDegree ≤ d w) :
    (a.value c v).natDegree ≤ a.bound d := by
  induction a with
  | const z => simp [value, bound]
  | wire w => exact hv w
  | neg a ih => simpa only [value, bound, natDegree_neg] using ih
  | add a b ha hb => exact (natDegree_add_le _ _).trans (max_le_max ha hb)
  | fit k aff ws =>
    simp only [value, bound]
    induction ws with
    | nil => cases aff <;> simp
    | cons w ws ih =>
      simp only [List.foldr_cons]
      refine (natDegree_add_le _ _).trans (max_le_max ?_ ih)
      exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact hv w)

end Affine

/-- One output wire, an affine correction, and the products added before relinearization. -/
structure Gate (W K : Type*) where
  out : W
  bias : Affine W K
  products : List (Affine W K × Affine W K)

namespace Gate
variable (g : Gate W K)

def inputs : List W := g.bias.inputs ++ g.products.flatMap fun p => p.1.inputs ++ p.2.inputs

def keys : List K := g.bias.keys ++ g.products.flatMap fun p => p.1.keys ++ p.2.keys

def value (c : Weights W K R) (v : W → R[X]) : R[X] :=
  g.products.foldr (fun p acc => p.1.value c v * p.2.value c v + acc) (g.bias.value c v)

/-- For degree use addition as the product rule. For depth use 1 + max. -/
def bound (mulRule : ℕ → ℕ → ℕ) (d : W → ℕ) : ℕ :=
  g.products.foldr (fun p acc => max (mulRule (p.1.bound d) (p.2.bound d)) acc) (g.bias.bound d)

theorem natDegree_value_le (c : Weights W K R) {v : W → R[X]} {d : W → ℕ}
    (hv : ∀ w, (v w).natDegree ≤ d w) :
    (g.value c v).natDegree ≤ g.bound (· + ·) d := by
  unfold value bound
  induction g.products with
  | nil => exact g.bias.natDegree_value_le c hv
  | cons p ps ih =>
    simp only [List.foldr_cons]
    exact (natDegree_add_le _ _).trans (max_le_max (natDegree_mul_le.trans
      (Nat.add_le_add (p.1.natDegree_value_le c hv) (p.2.natDegree_value_le c hv))) ih)

end Gate

abbrev Program (W K : Type*) := List (Gate W K)

variable [DecidableEq W]

/-- In a valid schedule each source has already been written, and no wire is overwritten. -/
def valid (known : List W) : Program W K → Bool
  | [] => true
  | g :: gs => !known.contains g.out && g.inputs.all known.contains && valid (g.out :: known) gs

/-- Every gate is executed once, even when more than one later expression uses its result. -/
def run (p : Program W K) (c : Weights W K R) (v : W → R[X]) : W → R[X] :=
  p.foldl (fun v g => Function.update v g.out (g.value c v)) v

def profile (p : Program W K) (mulRule : ℕ → ℕ → ℕ) (d : W → ℕ) : W → ℕ :=
  p.foldl (fun d g => Function.update d g.out (g.bound mulRule d)) d

theorem run_append (p q : Program W K) (c : Weights W K R) (v : W → R[X]) :
    run (p ++ q) c v = run q c (run p c v) := List.foldl_append

/-- Soundness for every wire, arbitrary coefficients, and arbitrary input polynomials. -/
theorem natDegree_run_le (p : Program W K) (c : Weights W K R) {v : W → R[X]} {d : W → ℕ}
    (hv : ∀ w, (v w).natDegree ≤ d w) (w : W) :
    (run p c v w).natDegree ≤ profile p (· + ·) d w := by
  induction p generalizing v d with
  | nil => exact hv w
  | cons g gs ih =>
    refine ih (v := Function.update v g.out (g.value c v))
      (d := Function.update d g.out (g.bound (· + ·) d)) ?_
    intro a
    by_cases h : a = g.out
    · subst a
      rw [Function.update_self, Function.update_self]
      exact g.natDegree_value_le c hv
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact hv a

/-- Multiplicative depth starts at zero and increases once per product on a path. -/
def wireDepth (p : Program W K) : W → ℕ :=
  profile p (fun a b => max a b + 1) fun _ => 0

structure Cost where
  products : ℕ
  relinearizations : ℕ
  depth : ℕ
  deriving DecidableEq, Repr

/-- The schedule depth includes all outputs of intermediate gates. -/
def cost (p : Program W K) : Cost :=
  ⟨(p.map fun g => g.products.length).sum,
    (p.filter fun g => !g.products.isEmpty).length,
    p.foldr (fun g acc => max (wireDepth p g.out) acc) 0⟩

/-- Independent branches add work but take the maximum of the two depths. -/
def Cost.parallel (a b : Cost) : Cost :=
  ⟨a.products + b.products, a.relinearizations + b.relinearizations, max a.depth b.depth⟩

end FusedCircuit
end RSFBase
