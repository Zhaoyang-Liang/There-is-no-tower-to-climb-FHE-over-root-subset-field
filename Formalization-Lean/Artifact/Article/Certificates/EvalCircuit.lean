import Artifact.Support.Polynomial.FusedCircuit

/-!
# Three EvalMod polynomial circuits

The fitted parameters remain arbitrary. Each gate lists all products that
are summed before a single relinearization. Source lists for affine forms
contain only the earlier d and b wires allowed by the schedule.
-/

noncomputable section
namespace RSF.EvalCircuit
open RSFBase.FusedCircuit Polynomial

inductive Variant
  | forms24 | forms23 | forms22
  deriving DecidableEq, Repr

inductive Wire
  | d1 | d2 | d4 | d8 | b1 | d16 | b2 | d32 | b3 | A1 | A2 | d64 | A3 | F
  | sq1 | sq2 | sq3 | sq4 | sq5 | out
  deriving DecidableEq, Repr

inductive Key
  | linear (r : ℕ) | correction (r : ℕ) | adjustB (i : ℕ) | adjustD (j : ℕ)
  deriving DecidableEq, Repr

open Wire Variant

abbrev Expr := Affine Wire Key
abbrev Schedule := Program Wire Key

/-- The d and b wires of depth strictly less than h. -/
def earlier : ℕ → List Wire
  | 0 => []
  | 1 => [d1]
  | 2 => [d1, d2]
  | 3 => [d1, d2, d4]
  | 4 => [d1, d2, d4, d8, b1]
  | 5 => [d1, d2, d4, d8, b1, d16, b2]
  | 6 => [d1, d2, d4, d8, b1, d16, b2, d32, b3]
  | _ => [d1, d2, d4, d8, b1, d16, b2, d32, b3, d64]

def Variant.linearEnabled (v : Variant) (r : ℕ) : Bool :=
  match v with
  | forms24 => true
  | forms23 => ![3, 5, 11, 14, 17, 21].contains r
  | forms22 => ![3, 5, 6, 8, 11, 14, 17, 21].contains r

def linearForm (v : Variant) (h r : ℕ) : Expr :=
  if v.linearEnabled r then .fit (.linear r) false (earlier h) else .const 0

def correction (h r : ℕ) : Expr := .fit (.correction r) true (earlier h)

def adjustB (v : Variant) (i : ℕ) : Expr :=
  if v = forms24 then .const 0 else .fit (.adjustB i) true (earlier (i + 2))

def adjustD (v : Variant) (h j : ℕ) : Expr :=
  if v = forms24 ∨ (v = forms23 ∧ j = 16) then .const (-2)
  else .fit (.adjustD j) true (earlier h)

/-- All three variants, in topological order. Each list of pairs is one group. -/
def core (v : Variant) : Schedule :=
  let L := linearForm v
  [⟨d2, .const (-2), [(.neg (.wire d1), .wire d1)]⟩,
   ⟨d4, .const (-2), [(.wire d2, .wire d2)]⟩,
   ⟨d8, .const (-2), [(.wire d4, .wire d4)]⟩,
   ⟨b1, adjustB v 1, [(.wire d4, L 2 1)]⟩,
   ⟨d16, adjustD v 4 16, [(.wire d8, .wire d8)]⟩,
   ⟨b2, adjustB v 2, [(.add (.wire d8) (L 3 2), .add (.wire b1) (L 3 3))]⟩,
   ⟨d32, adjustD v 5 32, [(.wire d16, .wire d16)]⟩,
   ⟨b3, adjustB v 3, [(.add (.wire d16) (L 4 4), .add (.wire b2) (L 4 5))]⟩,
   ⟨A1, correction 5 10, [(.add (.wire b2) (L 4 6), L 4 7),
                            (.add (.wire d16) (L 4 8), L 4 9)]⟩,
   ⟨A2, correction 6 13, [(.add (.wire d32) (L 5 11), L 5 12)]⟩,
   ⟨d64, adjustD v 6 64, [(.wire d32, .wire d32)]⟩,
   ⟨A3, correction 6 19, [(.add (.wire d32) (L 5 14), .wire A1),
                            (L 5 15, L 5 16),
                            (.add (.wire b3) (L 5 17), L 5 18)]⟩,
   ⟨F, correction 7 24, [(L 6 20, .wire A2),
                          (.add (.wire d64) (L 6 21), .wire A3),
                          (L 6 22, L 6 23)]⟩]

/-- Six squarings followed by subtraction of one, fused into the final bias. -/
def finish : Schedule :=
  [⟨sq1, .const 0, [(.wire F, .wire F)]⟩,
   ⟨sq2, .const 0, [(.wire sq1, .wire sq1)]⟩,
   ⟨sq3, .const 0, [(.wire sq2, .wire sq2)]⟩,
   ⟨sq4, .const 0, [(.wire sq3, .wire sq3)]⟩,
   ⟨sq5, .const 0, [(.wire sq4, .wire sq4)]⟩,
   ⟨out, .const (-1), [(.wire sq5, .wire sq5)]⟩]

def circuit (v : Variant) : Schedule := core v ++ finish

def numForms : Variant → ℕ
  | forms24 => 24
  | forms23 => 23
  | forms22 => 22

/-- The input d₁ = 2X has degree at most one. -/
def startDegree (w : Wire) : ℕ := if w = d1 then 1 else 0

def degreeBound (v : Variant) : Wire → ℕ := profile (core v) (· + ·) startDegree

theorem circuit_valid (v : Variant) : valid [d1] (circuit v) = true := by
  cases v <;> decide

theorem fitted_forms (v : Variant) :
    ((circuit v).flatMap Gate.keys).Nodup ∧
      ((circuit v).flatMap Gate.keys).length = numForms v := by
  cases v <;> decide

theorem product_groups (v : Variant) :
    (core v).map (fun g => g.products.length) = [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 3, 3] := by
  cases v <;> decide

/-- The d, b, A and F degree bounds in the order used in the proof. -/
theorem core_degrees (v : Variant) :
    [d1, d2, d4, d8, d16, d32, d64, b1, b2, b3, A1, A2, A3, F].map (degreeBound v) =
      [1, 2, 4, 8, 16, 32, 64, 6, 14, 30, 24, 48, 56, 120] := by
  cases v <;> decide

theorem core_cost (v : Variant) : cost (core v) = ⟨18, 13, 7⟩ := by
  cases v <;> decide

theorem circuit_cost (v : Variant) : cost (circuit v) = ⟨24, 19, 13⟩ := by
  cases v <;> decide

theorem circuit_parallel_cost (v u : Variant) :
    (cost (circuit v)).parallel (cost (circuit u)) = ⟨48, 38, 13⟩ := by
  rw [circuit_cost, circuit_cost]
  rfl

variable {R : Type*} [CommRing R]

def input (w : Wire) : R[X] := if w = d1 then C (2 : R) * X else 0

def corePolynomial (v : Variant) (c : Weights Wire Key R) : R[X] := run (core v) c input F

def outputPolynomial (v : Variant) (c : Weights Wire Key R) : R[X] :=
  run (circuit v) c input out

theorem natDegree_input_le (w : Wire) : (input w : R[X]).natDegree ≤ startDegree w := by
  unfold input startDegree
  split
  · exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le)
  · exact natDegree_zero.le

/-- Every value computed before the six final squarings satisfies the
degree bound calculated from its actual source wires. -/
theorem natDegree_core_wire (v : Variant) (c : Weights Wire Key R) (w : Wire) :
    (run (core v) c input w).natDegree ≤ degreeBound v w :=
  natDegree_run_le (core v) c natDegree_input_le w

theorem natDegree_corePolynomial (v : Variant) (c : Weights Wire Key R) :
    (corePolynomial v c).natDegree ≤ 120 := by
  have h : degreeBound v F = 120 := by cases v <;> decide
  exact (natDegree_core_wire v c F).trans_eq h

theorem run_finish (c : Weights Wire Key R) (v : Wire → R[X]) :
    run finish c v out = v F ^ 64 - 1 := by
  simp only [run, finish, List.foldl_cons, List.foldl_nil, Function.update_self, Gate.value,
    List.foldr_cons, List.foldr_nil, Affine.value, Int.cast_zero, Int.cast_neg, Int.cast_one,
    map_zero, map_neg, map_one, add_zero, ← sq, ← pow_mul, sub_eq_add_neg]
  rfl

/-- The scheduled output polynomial, including the final subtraction. -/
theorem outputPolynomial_eq (v : Variant) (c : Weights Wire Key R) :
    outputPolynomial v c = corePolynomial v c ^ 64 - 1 := by
  rw [outputPolynomial, circuit, run_append, run_finish, corePolynomial]

/-- The allowed d and b sources are exactly the earlier wires at every
depth used by a fitted form, as verified from the dependency graph. -/
theorem earlier_eq_filter (v : Variant) :
    ∀ h : Fin 8, earlier h.val =
      [d1, d2, d4, d8, b1, d16, b2, d32, b3, d64].filter
        (fun w => decide (wireDepth (core v) w < h.val)) := by
  cases v <;> decide

@[simp] theorem eval_input_d1 (x : R) : (input d1).eval x = 2 * x := by
  simp [input]

theorem eval_outputPolynomial (v : Variant) (c : Weights Wire Key R) (x : R) :
    (outputPolynomial v c).eval x = (corePolynomial v c).eval x ^ 64 - 1 := by
  rw [outputPolynomial_eq, eval_sub, eval_pow, eval_one]

end RSF.EvalCircuit

namespace RSF
open EvalCircuit RSFBase.FusedCircuit

/-- Exact scheduled cost, irrespective of the fitted weights. Each independent
branch may use any variant. The degree is measured before the final squarings. -/
theorem evalMod_cost {R : Type*} [CommRing R] (v u : Variant) (c : Weights Wire Key R) :
    (corePolynomial v c).natDegree ≤ 120 ∧
    outputPolynomial v c = corePolynomial v c ^ 64 - 1 ∧
    cost (core v) = ⟨18, 13, 7⟩ ∧
    cost (circuit v) = ⟨24, 19, 13⟩ ∧
    (cost (circuit v)).parallel (cost (circuit u)) = ⟨48, 38, 13⟩ :=
  ⟨natDegree_corePolynomial v c, outputPolynomial_eq v c, core_cost v, circuit_cost v,
    circuit_parallel_cost v u⟩

end RSF
