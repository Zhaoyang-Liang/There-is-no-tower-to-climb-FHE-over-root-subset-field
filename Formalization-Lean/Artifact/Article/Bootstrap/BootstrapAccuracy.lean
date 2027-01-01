import Artifact.Article.Bootstrap.FullRecovery
import Artifact.Article.Encoding.TripleBounds

/-! # Full-slot accuracy for triples (T3)

At a correctly lifted sample the recovered vectors and the decoded output
are ordinary real and complex vectors. All operational errors are charged
at the actual perturbed input. The exit error is outside the gain factor.
-/

noncomputable section
namespace RSF
open RSFBase NoiseAnalysis Set Matrix
open scoped ComplexConjugate

variable {I : Type*} [Fintype I]

def mismatch (D : Finset I) (hD : D.Nonempty) (a b : I → ℂ) : ℝ :=
  D.sup' hD fun k => ‖a k * b k - 1‖

def exitGain (D : Finset I) (hD : D.Nonempty) (S : Matrix I I ℂ) (b : I → ℂ) : ℝ :=
  D.sup' hD fun k => √(∑ i, ‖S k i‖ ^ 2) * ‖b k‖

theorem weighted_exit (D : Finset I) (hD : D.Nonempty) (S : Matrix I I ℂ)
    (x₀ xhat : I → ℝ) (u a b d : I → ℂ) (he : ∀ k ∈ D, project (S k) x₀ = a k * u k)
    {ρ Es Ed : ℝ} (hu : ∀ k ∈ D, ‖u k‖ ≤ ρ) (hx : l2 (xhat - x₀) ≤ Es)
    (hd : ∀ k ∈ D, ‖d k‖ ≤ Ed) :
    D.sup' hD (fun k => ‖b k * project (S k) xhat + d k - u k‖) ≤
      ρ * mismatch D hD a b + exitGain D hD S b * Es + Ed := by
  refine (all_slot_real D hD S x₀ xhat u a b d he hx hd).trans (add_le_add ?_ le_rfl)
  apply (Finset.sup'_le_iff _ _).mpr
  intro k hk
  rw [mul_comm ‖a k * b k - 1‖, mul_comm ‖b k‖]
  refine add_le_add (mul_le_mul (hu k hk)
    (Finset.le_sup' (fun j => ‖a j * b j - 1‖) hk)
    (norm_nonneg _) ((norm_nonneg _).trans (hu k hk))) ?_
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (realRowOperator_le _) (norm_nonneg _)).trans
      (Finset.le_sup' (fun j => √(∑ i, ‖S j i‖ ^ 2) * ‖b j‖) hk))
    ((l2_nonneg _).trans hx)

variable {m : ℕ} {v : Fin m → ℂ}
local notation "T" => powersetCard (Fin m) 3

def idealSchur (hm : 3 ≤ m) (v : Fin m → ℂ) (y : T → ℂ) : T → ℝ :=
  fun i => (((schurMatrix hm v)⁻¹ *ᵥ y) i).re

theorem idealSchur_eval (hm : 3 ≤ m) (hv : Function.Injective v)
    (hc : ∀ i, conj (v i) = v i.rev) (y : T → ℂ)
    (hy : ConjVector (subsetConjugation 3 Fin.revPerm) y) (k : T) :
    project (schurMatrix hm v k) (idealSchur hm v y) = y k := by
  let S := schurMatrix hm v
  have hi := (triple_inverse_real_iff hm hv hc y).2.mpr hy
  have he : (fun i => (idealSchur hm v y i : ℂ)) = S⁻¹ *ᵥ y := by
    funext i
    apply Complex.ext
    · rfl
    · exact (hi i).symm
  change (S *ᵥ (fun i => (idealSchur hm v y i : ℂ))) k = y k
  rw [he, mulVec_mulVec, mul_nonsing_inv S (isUnit_det_schurMatrix hm hv), one_mulVec]

theorem bootstrap_accuracy (hm : 3 ≤ m) (hv : Function.Injective v)
    (hc : ∀ i, conj (v i) = v i.rev) (D : Finset T) (hD : D.Nonempty)
    (u a b d : T → ℂ) (hy : ConjVector (subsetConjugation 3 Fin.revPerm) (a * u))
    (F : ℂ → ℂ) (x xhat ε : T → ℝ) (h : T → ℤ) (ζ : T → ℂ)
    {J η ηmax E Ein Eop Ed ρ : ℝ} (hJ : 0 ≤ J) (hη : 0 ≤ η) (hE : 0 ≤ E)
    (hx : ∀ i, |x i| ≤ 1 / 8) (hh : ∀ i, |(h i : ℝ)| ≤ J)
    (hζ : ∀ i, ‖ζ i‖ ≤ η) (hmx : η ≤ ηmax) (he : ∀ i, ε i = 1 ∨ ε i = -1)
    (hF : ∀ i, EvalRectangleBound F J (ε i) E ηmax)
    (hin : l2 (x - idealSchur hm v (a * u)) ≤ Ein)
    (hop : l2 (xhat - fun i => recover (ε i) (evalOutput F J (x i) (ε i) (h i) (ζ i))) ≤ Eop)
    (hu : ∀ k ∈ D, ‖u k‖ ≤ ρ) (hd : ∀ k ∈ D, ‖d k‖ ≤ Ed) :
    let S := schurMatrix hm v
    D.sup' hD (fun k => ‖b k * project (S k) xhat + d k - u k‖) ≤
      ρ * mismatch D hD a b + exitGain D hD S b * schurBudget x J η E Ein Eop + Ed :=
  weighted_exit D hD (schurMatrix hm v) _ _ u a b d
    (fun k _ => idealSchur_eval hm hv hc _ hy k) hu
    (schur_accuracy F _ x xhat ε h ζ hJ hη hE hx hh hζ hmx he hF hin hop) hd

/-- Full-slot accuracy (L51) from the six individual squarings and final
subtraction. The StC error is measured at the computed evaluator output.
The last bound retains each real row norm inside the maximum. -/
theorem full_slot_accuracy (hm : 3 ≤ m) (hv : Function.Injective v)
    (hc : ∀ i, conj (v i) = v i.rev) (D : Finset T) (hD : D.Nonempty)
    (u a b d : T → ℂ) (hy : ConjVector (subsetConjugation 3 Fin.revPerm) (a * u))
    (F : ℂ → ℂ) (x xhat ε : T → ℝ) (h : T → ℤ) (ζ : T → ℂ)
    (steps : T → ℕ → ℂ) (rhat : T → ℂ) (d₀ wsub : T → ℝ) (w : T → ℕ → ℝ)
    {J η ηmax E Ein Eret Ed : ℝ}
    (hx : ∀ i, |x i| ≤ 1 / 8) (hh : ∀ i, |(h i : ℝ)| ≤ J)
    (hζ : ∀ i, ‖ζ i‖ ≤ η) (hmx : η ≤ ηmax) (he : ∀ i, ε i = 1 ∨ ε i = -1)
    (hF : ∀ i, EvalRectangleBound F J (ε i) E ηmax)
    (hin : l2 (x - idealSchur hm v (a * u)) ≤ Ein)
    (hret : l2 (xhat - fun i => recover (ε i) (rhat i)) ≤ Eret)
    (hd : ∀ k ∈ D, ‖d k‖ ≤ Ed) :
    let z := fun i => evalBase F J (x i) (ε i) (h i) (ζ i)
    let d₆ := fun i => squareBound (z i) (d₀ i) (w i) 6 + wsub i
    let Eop := l2 d₆ / (2 * Real.pi) + Eret
    let Es := schurBudget x J η E Ein Eop
    let S := schurMatrix hm v
    (∀ i, ‖squareError (z i) (steps i) 0‖ ≤ d₀ i) →
    (∀ i j, j < 6 → ‖squareInjection (z i) (steps i) (j+1)‖ ≤ w i (j+1)) →
    (∀ i, ‖rhat i - (steps i 6 - 1)‖ ≤ wsub i) →
    l2 (xhat - fun i => recover (ε i) (z i ^ 64 - 1)) ≤ Eop ∧
    l2 (xhat - idealSchur hm v (a * u)) ≤ Es ∧
    D.sup' hD (fun k => ‖b k * project (S k) xhat + d k - u k‖) ≤
      D.sup' hD (fun k => ‖a k * b k - 1‖ * ‖u k‖ + ‖b k‖ * ‖realRowOperator (S k)‖ * Es) + Ed := by
  intro z d₆ Eop Es S h₀ hw hsub
  have hop := recovery_operation ε (fun i => z i ^ 64 - 1) rhat xhat d₆ he
    (fun i => last_subtraction _ _ _ (h₀ i) (hw i) (hsub i)) hret
  let i := hD.choose
  have hJ := (abs_nonneg _).trans (hh i)
  have hη := (norm_nonneg _).trans (hζ i)
  obtain ⟨hre,him⟩ := evalRecovery_rectangle (hx i) (hh i) (hζ i) hmx
  have hE := (norm_nonneg _).trans (hF i _ hre him)
  have hs := schur_accuracy F _ x xhat ε h ζ hJ hη hE hx hh hζ hmx he hF hin hop
  exact ⟨hop,hs,all_slot_real D hD S _ _ u a b d
    (fun k _ => idealSchur_eval hm hv hc _ hy k) hs hd⟩

end RSF
