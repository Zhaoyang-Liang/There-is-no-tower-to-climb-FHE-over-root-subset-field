import Artifact.Article.Arithmetic.ArithmeticSweep
import Artifact.Support.LinearAlgebra.GridTraceProduct
import Artifact.Support.Polynomial.GridTraceReduction
import Artifact.Support.LinearAlgebra.GridProductScale

/-! # The single-product execution and its per-prime operation bound

The schedule owns exactly the slots in Resident, plus transient registers
and line buffers. One-dimensional kernels include normalization. The model
charges one unit per field operation and field-element transfer. Integer
address generation, index deduplication, prime selection and transform-plan
preparation are outside the measured online field computation.
-/

noncomputable section
namespace RSF.ArithmeticTrace
open RSFBase RSFBase.GridTrace RSFBase.GridProductCost
open Matrix Set MvPolynomial Module

variable {k m n F G W : ℕ} {K : Type*} [Field K]

/-- Three full grids, two input vectors and one output, and the strictly
increasing product table. The sum separates all simultaneously live slots. -/
abbrev Resident (k m n : ℕ) :=
  (Fin 3 × (Fin k → Fin n)) ⊕ (Fin 3 × powersetCard (Fin m) k) ⊕ powersetCard (Fin n) k

theorem space_eq_slots :
    space k m n W = Nat.card (Resident k m n) + max (2 * n + W) 3 := by
  simp only [space, Resident, Nat.card_sum, Nat.card_prod, Nat.card_fin, add_assoc]

theorem work_eq_stages :
    work k m n F G = expandedBudget k m n F G +
      (Nat.card (GridLines k n) * ((m - k) * 9) + Nat.card (powersetCard (Fin m) k) * 2) := by
  simp only [work, otherWork, expandedBudget, convolutionBudget, ReductionVisits, Nat.card_prod,
    Nat.card_fin]
  ring

/-- The final vector is obtained by one read and one write per index. -/
def extract (hmn : m ≤ n) (x : Grid k n K) : Run (powersetCard (Fin m) k → K) :=
  tabulate fun J => read x (arithmeticAddress hmn J)

omit [Field K] in
theorem extract_meets (hmn : m ≤ n) (x : Grid k n K) :
    Meets (extract hmn x) (fun J => x (arithmeticAddress hmn J))
      (Nat.card (powersetCard (Fin m) k) * 2) 0 := by
  refine tabulate_meets (w := 1) (f := fun J => read x (arithmeticAddress hmn J)) ?_
  exact fun _ => ⟨rfl, le_rfl, le_rfl⟩

/-- The program uses the two provided line kernels, without calling a
whole-grid transform or a polynomial arithmetic oracle. -/
def execute (hk : 2 ≤ k) (h : k < m) (hn : 2 * m - k ≤ n) (f g : LineOp n K)
    (v u : powersetCard (Fin m) k → K) : Run (powersetCard (Fin m) k → K) :=
  ((expandedProduct h.le (by omega : m ≤ n) f g v u).bind fun X =>
    (sweep (reduceLine (by omega : m - k < m) (by omega : m + (m - k) ≤ n)) X).bind
      (extract (by omega : m ≤ n))).frame (Nat.card (Resident k m n))

variable {ζ : K} {f g : LineOp n K}

theorem execute_meets (hk : 2 ≤ k) (h : k < m) (hn : 2 * m - k ≤ n)
    (hζ : IsPrimitiveRoot ζ n)
    (hf : ∀ y, Meets (f y) (nttMatrix n ζ *ᵥ y) F W)
    (hg : ∀ y, Meets (g y) (((n : K)⁻¹ • nttMatrix n ζ⁻¹) *ᵥ y) G W)
    (v u : powersetCard (Fin m) k → K) :
    Meets (execute hk h hn f g v u)
      (fun J => coeff (alternantExponent J 1)
        (gridReduce ((intTrinomial m).map (algebraMap ℤ K))
          (alternantCombination h.le v * monomialCombination h.le u)))
      (work k m n F G) (space k m n W) := by
  have hmn : m ≤ n := by omega
  have hr : m - k < m := by omega
  have hn' : m + (m - k) ≤ n := by omega
  rw [execute, work_eq_stages, space_eq_slots]
  apply Meets.frame
  refine Meets.next (expandedProduct_meets h.le hmn hf hg v u) ?_
  refine Meets.next ((reduce_meets hr hn' _).weaken le_rfl (le_max_right _ _)) ?_
  rw [← funext (arithmeticSweep_gridProduct hk h hn hζ v u)]
  exact (extract_meets hmn _).weaken le_rfl (Nat.zero_le _)

variable {R : Type*} [CommRing R] {B S : Basis (powersetCard (Fin m) k) ℤ R}

/-- In the actual integral bases, the field array is the reduction of the
Schur vector of the ring product. The same run provides both resource bounds. -/
theorem execute_integral (hk : 2 ≤ k) (h : k < m) (hn : 2 * m - k ≤ n)
    (hζ : IsPrimitiveRoot ζ n)
    (hf : ∀ y, Meets (f y) (nttMatrix n ζ *ᵥ y) F W)
    (hg : ∀ y, Meets (g y) (((n : K)⁻¹ • nttMatrix n ζ⁻¹) *ᵥ y) G W)
    (H : BasisArithmetic h.le B S) (z w : R) :
    Meets (execute hk h hn f g ((algebraMap ℤ K) ∘ S.equivFun z)
      ((algebraMap ℤ K) ∘ B.equivFun w)) ((algebraMap ℤ K) ∘ S.equivFun (z * w))
      (work k m n F G) (space k m n W) := by
  have ht := execute_meets hk h hn hζ hf hg ((algebraMap ℤ K) ∘ S.equivFun z)
    ((algebraMap ℤ K) ∘ B.equivFun w)
  refine ⟨ht.result.trans ?_, ht.steps, ht.space⟩
  funext J
  rw [← map_alternantCombination, ← map_monomialCombination, ← map_mul,
    gridReduceOver_map_int (intTrinomial_monic (by omega)), coeff_map, H.read_product]
  rfl

open Filter Asymptotics

private theorem nat_mono_bigO {α : Type*} {l : Filter α} {x y : α → ℕ}
    (h : ∀ t, x t ≤ y t) :
    (fun t => (x t : ℝ)) =O[l] (fun t => (y t : ℝ)) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast h t

/-- The costs are those of the runs themselves. The field, primitive
root, vector lengths, input data and implementations can all vary across
the family. Only the subset size and asymptotic constants are fixed. -/
theorem execute_isBigO {α : Type*} {l : Filter α} {E : α → Type*} [∀ t, Field (E t)]
    {μ ν fw bw temp : α → ℕ} {root : ∀ t, E t}
    {forward backward : ∀ t, LineOp (ν t) (E t)}
    (hk : 2 ≤ k) (hm : ∀ t, k < μ t) (hn : ∀ t, 2 * μ t - k ≤ ν t)
    (hz : ∀ t, IsPrimitiveRoot (root t) (ν t))
    (hf : ∀ t y, Meets (forward t y) (nttMatrix (ν t) (root t) *ᵥ y) (fw t) (temp t))
    (hg : ∀ t y, Meets (backward t y)
      (((ν t : E t)⁻¹ • nttMatrix (ν t) (root t)⁻¹) *ᵥ y) (bw t) (temp t))
    (hpad : (fun t => (ν t : ℝ)) =O[l] (fun t => (μ t : ℝ)))
    (hwf : (fun t => (fw t : ℝ)) =O[l] (fun t => (ν t : ℝ) * Real.logb 2 (ν t)))
    (hwb : (fun t => (bw t : ℝ)) =O[l] (fun t => (ν t : ℝ) * Real.logb 2 (ν t)))
    (hs : (fun t => (temp t : ℝ)) =O[l] (fun t => (ν t : ℝ)))
    (v u : ∀ t, powersetCard (Fin (μ t)) k → E t) :
    let run := fun t => execute hk (hm t) (hn t) (forward t) (backward t) (v t) (u t)
    ((fun t => ((run t).work : ℝ)) =O[l]
      (fun t => ((μ t).choose k : ℝ) * Real.logb 2 ((μ t).choose k))) ∧
    ((fun t => ((run t).peak : ℝ)) =O[l] (fun t => ((μ t).choose k : ℝ))) := by
  intro run
  have hr (t : α) := execute_meets hk (hm t) (hn t) (hz t) (hf t) (hg t) (v t) (u t)
  have hc := product_isBigO_of_line_bounds hk
    (Eventually.of_forall fun t => ⟨hm t, hn t⟩) hpad hwf hwb hs
  exact ⟨(nat_mono_bigO (fun t => (hr t).steps)).trans hc.1,
    (nat_mono_bigO (fun t => (hr t).space)).trans hc.2⟩

end RSF.ArithmeticTrace
