import Artifact.Support.HomomorphicEncryption.SharedDigits
import Artifact.Article.Transforms.NeighborRecovery

/-! # Shared multipliers for digits extracted before the triple NeighborTrace -/

noncomputable section
namespace RSF

open RSFBase RSFBase.HomomorphicEncryption RootSubsetFields Set Matrix Module

variable {m : ℕ} {R Λ : Type*} [CommRing R] [Fintype Λ]

/-- Combine the two powers of the coordinate operator with the input
commutator. Any integral alignment is already included in C. -/
def digitTraceBlock (C : Matrix (Fin m) (Fin m) ℤ) (i : Fin 3 × Fin (m-3)) :
    Matrix (Fin m) (Fin m) ℤ :=
  let X := mulXTrinomial m
  X ^ i.1.val * (X * C - C * X) * X ^ i.2.val

/-- These are exactly the integral maps applied to the second components. -/
def digitTraceMap (S : Basis (powersetCard (Fin m) 3) ℤ R)
    (C : Λ → Matrix (Fin m) (Fin m) ℤ) (i : Fin 3 × Fin (m-3)) (l : Λ) : R →ₗ[ℤ] R :=
  additiveCompoundMap S (digitTraceBlock (C l) i)

omit [Fintype Λ] in
/-- The Schur matrix of the trace moment is the third additive compound. -/
theorem digitTraceMap_matrix (S : Basis (powersetCard (Fin m) 3) ℤ R)
    (C : Λ → Matrix (Fin m) (Fin m) ℤ) (i : Fin 3 × Fin (m-3)) (l : Λ) :
    LinearMap.toMatrix S S (digitTraceMap S C i l) =
      additiveCompound 3 (digitTraceBlock (C l) i) := by
  rw [digitTraceMap, additiveCompoundMap, LinearMap.toMatrix_toLin]

/-- The coordinate formulas, including recovery in the monomial basis.
Each distinct row contributes its shared multiplier times its given residual. -/
theorem digitTrace_coordinates {ℓ : ℕ} (B S : Basis (powersetCard (Fin m) 3) ℤ R)
    (C : Λ → Matrix (Fin m) (Fin m) ℤ) (d : Λ → Fin ℓ → R)
    (e : Fin 3 × Fin (m-3) → Fin ℓ → R) :
    let A := S.toMatrix B
    let U := fun i l => additiveCompound 3 (digitTraceBlock (C l) i)
    let D := sharedDigits (digitTraceMap S C) d
    (∀ i j, A *ᵥ B.repr (D i j) = ∑ l, U i l *ᵥ (A *ᵥ B.repr (d l j))) ∧
    (∀ i j, A⁻¹ *ᵥ (∑ l, U i l *ᵥ (A *ᵥ B.repr (d l j))) = B.repr (D i j)) ∧
    (∑ l, digitError (fun i j => digitTraceMap S C i l (d l j)) e) =
      ∑ i, ∑ j, D i j * e i j := by
  intro A U D
  refine ⟨fun i j => ?_, fun i j => ?_, sharedDigits_error (digitTraceMap S C) d e⟩
  · simpa only [digitTraceMap_matrix] using
      sharedDigits_coordinates (digitTraceMap S C) B S d i j
  · simpa only [digitTraceMap_matrix] using
      sharedDigits_inverse_coordinates (digitTraceMap S C) B S d i j

/-- Reconstruction of the transformed balanced digits at the active modulus
with the full key rows restricted to the required digit indices. -/
theorem digitTrace_accumulator (B S : Basis (powersetCard (Fin m) 3) ℤ R)
    (C : Λ → Matrix (Fin m) (Fin m) ℤ) (P Q G L : ℕ) (hQ : Odd Q) (hG : Odd G)
    (hG3 : 3 ≤ G) (hLQ : L ∣ Q) (s : R) (F : Fin 3 × Fin (m-3) → R)
    (c : Λ → R × R) (a e : Fin 3 × Fin (m-3) → Fin (Nat.clog G Q) → R) :
    let red := basisReduction B
    let x := fun l => (c l).2
    let d := digitVector B G L ∘ x
    let D := sharedDigits (digitTraceMap S C) d
    let A := S.toMatrix B
    let U := fun i l => additiveCompound 3 (digitTraceBlock (C l) i)
    let a' := levelRows G hQ hLQ ∘ a
    let e' := levelRows G hQ hLQ ∘ e
    (∀ i j, A *ᵥ B.repr (D i j) = ∑ l, U i l *ᵥ (A *ᵥ B.repr (d l j))) ∧
    (∀ i, ∑ j, (G : R) ^ j.val * D i j = sharedInputs (digitTraceMap S C) (red L ∘ x) i) ∧
    (∑ l, digitError (fun i j => digitTraceMap S C i l (d l j)) e') =
      ∑ i, ∑ j, D i j * e' i j ∧
    ((P * L : ℕ) : R) ∣ phase s (accumulator red P Q G L s F D a' e') -
      ((P : R) * target (sharedInputs (digitTraceMap S C) x) F +
        ∑ i, ∑ j, D i j * e' i j) := by
  intro red x d D A U a' e'
  have hd := digitTrace_coordinates B S C d e'
  exact ⟨hd.1, sharedDigits_balanced (digitTraceMap S C) B (hQ.of_dvd_nat hLQ) hG hG3 x,
    hd.2.2, sharedDigits_accumulator (digitTraceMap S C) B P Q G L hQ hG hG3 hLQ s F x a e⟩

set_option maxHeartbeats 800000 in
/-- For the actual trinomial order the same maps recover the trace target
from all second components and provide the shared digit coordinates. -/
theorem trinomial_digitTrace (hm : 2 ≤ m) (hev : Even m) (hlt : 3 < m)
    (T : Finset (Roots (trinomial m))) (t : Fin 3 ↪ Roots (trinomial m))
    (ht : Finset.univ.map t = T) (g : Fin m ≃ Roots (trinomial m))
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    let A := coefficientRing (root p) T
    let X := mulXTrinomial m
    ∃ (B S : Basis (powersetCard (Fin m) 3) ℤ A) (F : Fin 3 × Fin (m-3) → A →+ A),
      (∀ J, ((B J).val : p.SplittingField) =
        monomialSymmValue (fun i => ((tupleSubsetEquiv hlt.le).symm J i).val) (root p ∘ t)) ∧
      (∀ J, ((S J).val : p.SplittingField) =
        schurValue ((tupleSubsetEquiv hlt.le).symm J) (root p ∘ t)) ∧
      ∀ (C : Λ → Matrix (Fin m) (Fin m) ℤ) (z : Λ → Fin m → ℤ) (c : Λ → A × A)
        (s : A) (G L : ℕ) (e : Fin 3 × Fin (m-3) → Fin (Nat.clog G L) → A),
        let M := fun l => X * C l - C l * X
        let Z := fun l => powerCombination X (z l)
        let x := fun l => (c l).2
        let U := fun i l => additiveCompound 3 (digitTraceBlock (C l) i)
        let d := digitVector B G L ∘ x
        let D := sharedDigits (digitTraceMap S C) d
        let R := S.toMatrix B
        (∀ i r, R *ᵥ B.repr (D i r) = ∑ l, U i l *ᵥ (R *ᵥ B.repr (d l r))) ∧
        (∑ l, digitError (fun i r => digitTraceMap S C i l (d l r)) e) =
          ∑ i, ∑ r, D i r * e i r ∧
        (∑ l, additiveCompoundMap S (M l + Z l) (phase s (c l))) =
          (∑ l, (additiveCompoundMap S (M l + Z l) (c l).1 +
            additiveCompoundMap S (Z l) (c l).2 * s)) +
          target (sharedInputs (digitTraceMap S C) x) (fun i => F i s) := by
  intro p A X
  obtain ⟨b, _, hb, _⟩ := integralCoordinates hm hev hlt.le T t ht
  obtain ⟨S, _, F, hS, _, _, hrec⟩ :=
    trinomial_neighbor_recovery hm hev (by decide) hlt T t ht g j
  let B := b.reindex (tupleSubsetEquiv hlt.le)
  refine ⟨B, S, F, ?_, hS, ?_⟩
  · intro J
    rw [show B J = _ from Basis.reindex_apply b (tupleSubsetEquiv hlt.le) J]
    exact hb _
  intro C z c s G L e M Z x U d D R
  have hd := digitTrace_coordinates B S C d e
  refine ⟨hd.1, hd.2.2, ?_⟩
  simp only [target, sharedInputs, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i l => digitTraceMap S C i l (x l) * F i s), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => hrec (C l) (z l) (c l).1 (c l).2 s

end RSF
