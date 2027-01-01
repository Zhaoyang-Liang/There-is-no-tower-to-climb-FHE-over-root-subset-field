import Artifact.Support.LinearAlgebra.GridTraceLines
import Artifact.Support.LinearAlgebra.GridTraceScatter

/-! # Serial execution of expanded grid multiplication -/

noncomputable section
namespace RSFBase.GridTrace
open GridProductCost Set Matrix

variable {k m n F G W : ℕ} {K : Type*} [Field K]
variable {f g : LineOp n K} {ζ : K}

/-- First transform both expanded inputs in place. Fill the strictly
increasing product table, restore its signed copies in a zeroed third
grid, then transform this grid back. -/
def convolution (f g : LineOp n K) (A B : Grid k n K) : Run (Grid k n K) :=
  (sweep (buffered f) A).bind fun X =>
  (sweep (buffered f) B).bind fun Y =>
  (pointProducts X Y).bind fun z =>
  zeroFill.bind fun c =>
  (signedScatter le_rfl z c).bind fun C =>
  sweep (buffered g) C

def convolutionBudget (k n F G : ℕ) : ℕ :=
  transformWork k n F G + 4 * Nat.card (powersetCard (Fin n) k) +
    Nat.card (Fin k → Fin n) + 3 * Nat.card (PermutationVisits k n)

/-- Both kernels are specified only on one-dimensional vectors. Their
work and scratch use may depend on the vector. No correctness or bound on
the composition is assumed. -/
theorem convolution_meets
    (hf : ∀ y, Meets (f y) (nttMatrix n ζ *ᵥ y) F W)
    (hg : ∀ y, Meets (g y) (((n : K)⁻¹ • nttMatrix n ζ⁻¹) *ᵥ y) G W)
    (A B : Grid k n K) :
    Meets (convolution f g A B) (gridProduct ζ A B)
      (convolutionBudget k n F G) (max (2 * n + W) 3) := by
  have fw (x : Grid k n K) :
      Meets (sweep (buffered f) x) (gridNTT ζ x)
        (Nat.card (GridLines k n) * (F + 4 * n)) (max (2 * n + W) 3) :=
    (transform_meets _ hf x).weaken le_rfl (le_max_left _ _)
  have bw (x : Grid k n K) :
      Meets (sweep (buffered g) x) (gridINTT ζ x)
        (Nat.card (GridLines k n) * (G + 4 * n)) (max (2 * n + W) 3) :=
    (transform_meets _ hg x).weaken le_rfl (le_max_left _ _)
  let a := Nat.card (GridLines k n) * (F + 4 * n)
  let b := Nat.card (GridLines k n) * (G + 4 * n)
  have he : convolutionBudget k n F G =
      a + (a + (Nat.card (powersetCard (Fin n) k) * 4 + (Nat.card (Fin k → Fin n) +
        (Nat.card (PermutationVisits k n) * 3 + b)))) := by
    unfold convolutionBudget transformWork a b
    ring
  rw [convolution, gridProduct, he]
  refine Meets.next (fw A) ?_
  refine Meets.next (fw B) ?_
  refine Meets.next ((pointProducts_meets _ _).weaken le_rfl (by omega)) ?_
  refine Meets.next (zeroFill_meets.weaken le_rfl (Nat.zero_le _)) ?_
  refine Meets.next ((restore_meets _).weaken le_rfl (by omega)) ?_
  exact bw _

/-- Both input arrays start from zero and are populated at distinct
addresses, even when the plain exponent tuple has a stabilizer. -/
def expandedProduct (h : k ≤ m) (hmn : m ≤ n) (f g : LineOp n K)
    (v u : powersetCard (Fin m) k → K) : Run (Grid k n K) :=
  zeroFill.bind fun a =>
  (signedScatter hmn v a).bind fun A =>
  zeroFill.bind fun b =>
  (plainScatter h hmn u b).bind fun B =>
  convolution f g A B

def expandedBudget (k m n F G : ℕ) : ℕ :=
  2 * Nat.card (Fin k → Fin n) + 5 * Nat.card (PermutationVisits k m) +
    convolutionBudget k n F G

theorem expandedProduct_meets (h : k ≤ m) (hmn : m ≤ n)
    (hf : ∀ y, Meets (f y) (nttMatrix n ζ *ᵥ y) F W)
    (hg : ∀ y, Meets (g y) (((n : K)⁻¹ • nttMatrix n ζ⁻¹) *ᵥ y) G W)
    (v u : powersetCard (Fin m) k → K) :
    Meets (expandedProduct h hmn f g v u)
      (gridProduct ζ (gridCoeffs n (alternantCombination h v))
        (gridCoeffs n (monomialCombination h u)))
      (expandedBudget k m n F G) (max (2 * n + W) 3) := by
  have he : expandedBudget k m n F G =
      Nat.card (Fin k → Fin n) + (Nat.card (PermutationVisits k m) * 3 +
        (Nat.card (Fin k → Fin n) + (Nat.card (PermutationVisits k m) * 2 +
          convolutionBudget k n F G))) := by
    unfold expandedBudget
    ring
  rw [expandedProduct, he]
  refine Meets.next (zeroFill_meets.weaken le_rfl (Nat.zero_le _)) ?_
  refine Meets.next ((signedInput_meets h hmn v).weaken le_rfl (by omega)) ?_
  refine Meets.next (zeroFill_meets.weaken le_rfl (Nat.zero_le _)) ?_
  refine Meets.next ((plainInput_meets h hmn u).weaken le_rfl (Nat.zero_le _)) ?_
  exact convolution_meets hf hg _ _

end RSFBase.GridTrace
