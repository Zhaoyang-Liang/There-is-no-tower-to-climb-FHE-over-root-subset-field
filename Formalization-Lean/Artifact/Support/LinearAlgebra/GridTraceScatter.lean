import Artifact.Support.LinearAlgebra.GridTrace
import Artifact.Support.LinearAlgebra.GridFrequency

/-! # Costed expansion, strict-frequency products and signed copies -/

noncomputable section
namespace RSFBase.GridTrace
open GridProductCost Set MvPolynomial

variable {k m n : ℕ} {K : Type*} [CommRing K]

/-- The integer sign is read from the index plan. A negative coefficient
requires one field negation. A positive coefficient needs no arithmetic. -/
def signedRead (x : powersetCard (Fin m) k → K) (p : PermutationVisits k m) : Run K :=
  ((read x p.2).bind fun a => if Equiv.Perm.sign p.1 = 1 then done a else neg a).frame 1

theorem signedRead_meets (x : powersetCard (Fin m) k → K) (p : PermutationVisits k m) :
    Meets (signedRead x p) ((Equiv.Perm.sign p.1 : ℤ) • x p.2) 2 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p.1) with h | h <;>
    simp only [signedRead, read, Run.bind, h, Run.frame] <;>
    constructor <;> simp [done, neg]

/-- An increasing exponent tuple with a chosen permutation, embedded in
the padded grid. The same pattern restores the transformed product. -/
def signedAddress (hmn : m ≤ n) (p : PermutationVisits k m) : Fin k → Fin n :=
  Fin.castLE hmn ∘ frequencyTuple p.2 ∘ p.1

def plainAddress (h : k ≤ m) (hmn : m ≤ n) (p : PermutationVisits k m) : Fin k → Fin n :=
  fun i => ⟨((tupleSubsetEquiv h).symm p.2 (p.1 i)).val, by
    have := ((tupleSubsetEquiv h).symm p.2 (p.1 i)).isLt
    have := i.isLt
    omega⟩

def signedScatter (hmn : m ≤ n) (x : powersetCard (Fin m) k → K)
    (u : (Fin k → Fin n) → K) : Run ((Fin k → Fin n) → K) :=
  scatter (signedAddress hmn) (signedRead x) u

def plainScatter (h : k ≤ m) (hmn : m ≤ n) (x : powersetCard (Fin m) k → K)
    (u : (Fin k → Fin n) → K) : Run ((Fin k → Fin n) → K) :=
  scatter (plainAddress h hmn) (fun p => read x p.2) u

theorem signedInput_meets (h : k ≤ m) (hmn : m ≤ n) (x : powersetCard (Fin m) k → K) :
    Meets (signedScatter hmn x 0) (gridCoeffs n (alternantCombination h x))
      (Nat.card (PermutationVisits k m) * 3) 1 := by
  refine scatter_meets (w := 2) _ _ _ _ ?_ ?_
  · intro p
    change Meets _ (coeff (alternantExponent p.2 p.1) (alternantCombination h x)) 2 1
    rw [coeff_alternantCombination]
    exact signedRead_meets _ _
  · intro d hd
    exact coeff_alternantCombination_eq_zero h x _ fun J σ he =>
      hd (σ, J) ((tupleExponent k n).injective he)

theorem plainInput_meets (h : k ≤ m) (hmn : m ≤ n) (x : powersetCard (Fin m) k → K) :
    Meets (plainScatter h hmn x 0) (gridCoeffs n (monomialCombination h x))
      (Nat.card (PermutationVisits k m) * 2) 0 := by
  refine scatter_meets (w := 1) _ _ _ _ ?_ ?_
  · intro p
    rw [gridCoeffs, coeff_monomialCombination h x p.2 (mem_exponentOrbit.mpr ⟨p.1, rfl⟩)]
    exact ⟨rfl, le_rfl, le_rfl⟩
  · intro d hd
    change coeff _ _ = 0
    apply notMem_support_iff.mp
    intro he
    obtain ⟨J, _, hj⟩ := (mem_support_monomialCombination_iff h x _).mp he
    obtain ⟨σ, hs⟩ := mem_exponentOrbit.mp hj
    exact hd (σ, J) (funext fun i => Fin.ext (congrFun hs i).symm)

theorem restore_meets (x : powersetCard (Fin n) k → K) :
    Meets (signedScatter le_rfl x 0) (signedFrequencyExtension x)
      (Nat.card (PermutationVisits k n) * 3) 1 := by
  refine scatter_meets (w := 2) _ _ _ _ ?_ ?_
  · intro p
    change Meets _ (signedFrequencyExtension x (frequencyTuple p.2 ∘ p.1)) 2 1
    rw [signedFrequencyExtension_perm]
    exact signedRead_meets _ _
  · intro d hd
    apply signedFrequencyExtension_repeated
    intro hinj
    obtain ⟨J, σ, rfl⟩ := exists_frequencyTuple_perm d hinj
    exact hd (σ, J) rfl

/-- Exactly two source reads and one multiplication, in two scalar
registers. Tabulation below charges the table write separately. -/
def productCell (A B : (Fin k → Fin n) → K) (J : powersetCard (Fin n) k) : Run K :=
  ((read A (frequencyTuple J)).bind fun a =>
    (read B (frequencyTuple J)).bind fun b => mul a b).frame 2

def pointProducts (A B : (Fin k → Fin n) → K) : Run (powersetCard (Fin n) k → K) :=
  tabulate (productCell A B)

theorem pointProducts_meets (A B : (Fin k → Fin n) → K) :
    Meets (pointProducts A B) (compressedProducts A B)
      (Nat.card (powersetCard (Fin n) k) * 4) 2 := by
  refine tabulate_meets (w := 3) (f := productCell A B) ?_
  intro J
  exact ⟨rfl, le_rfl, le_rfl⟩

theorem pointProducts_work (A B : (Fin k → Fin n) → K) :
    (pointProducts A B).work = 4 * n.choose k := by
  rw [← compressedProducts_count, mul_comm, Nat.card_eq_fintype_card]
  simp only [pointProducts, tabulate, productCell, Run.frame, Run.bind, mul, read,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

end RSFBase.GridTrace
