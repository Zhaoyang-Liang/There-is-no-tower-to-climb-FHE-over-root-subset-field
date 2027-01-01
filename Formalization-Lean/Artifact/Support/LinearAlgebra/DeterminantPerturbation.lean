import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Perturbation of a determinant under uniform entrywise errors -/

namespace RSFBase

variable {ι K : Type*} [NormedField K] {M δ : ℝ}

/-- Expand a product one factor at a time. The bound vanishes on the empty product. -/
theorem norm_prod_sub_prod_le_of_entrywise (s : Finset ι) {x y : ι → K}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (h : ∀ i, ‖x i - y i‖ ≤ δ) (hb : ∀ i, ‖y i‖ ≤ M) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ (M + δ) ^ s.card - M ^ s.card := by
  classical
  have hx (i : ι) : ‖x i‖ ≤ M + δ :=
    (norm_le_norm_sub_add (x i) (y i)).trans ((add_le_add (h i) (hb i)).trans_eq (add_comm _ _))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hp : ‖∏ i ∈ s, x i‖ ≤ (M + δ) ^ s.card := by
      rw [norm_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hx i)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      show x a * (∏ i ∈ s, x i) - y a * (∏ i ∈ s, y i) =
        (x a - y a) * (∏ i ∈ s, x i) + y a * ((∏ i ∈ s, x i) - ∏ i ∈ s, y i) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (h a) hp (norm_nonneg _) hδ)
      (mul_le_mul (hb a) ih (norm_nonneg _) hM)).trans_eq ?_
    rw [pow_succ, pow_succ]
    ring

/-- Each term of the Leibniz formula has the same product perturbation bound. -/
theorem norm_det_sub_det_le_of_entrywise [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι K}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (h : ∀ i j, ‖A i j - B i j‖ ≤ δ)
    (hb : ∀ i j, ‖B i j‖ ≤ M) :
    ‖A.det - B.det‖ ≤ (Fintype.card ι).factorial *
      ((M + δ) ^ Fintype.card ι - M ^ Fintype.card ι) := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, ((M + δ) ^ Fintype.card ι - M ^ Fintype.card ι) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hσ : ‖((Equiv.Perm.sign σ : ℤ) : K)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [← mul_sub, norm_mul, hσ, one_mul]
      simpa only [Finset.card_univ] using norm_prod_sub_prod_le_of_entrywise
        (x := fun i => A (σ i) i) (y := fun i => B (σ i) i) Finset.univ hM hδ
        (fun i => h _ _) (fun i => hb _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem det3_error {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (h : ∀ i j, ‖A i j - B i j‖ ≤ 1 / 10 ^ 6) (hb : ∀ i j, ‖B i j‖ ≤ 300) :
    ‖A.det - B.det‖ ≤ 2 := by
  refine (norm_det_sub_det_le_of_entrywise (by norm_num) (by norm_num) h hb).trans ?_
  norm_num [Nat.factorial]

theorem det3_ratio_bound {S H s h : Matrix (Fin 3) (Fin 3) ℂ}
    (hs : ∀ i j, ‖S i j - s i j‖ ≤ 1 / 10 ^ 6)
    (hh : ∀ i j, ‖H i j - h i j‖ ≤ 1 / 10 ^ 6)
    (hbs : ∀ i j, ‖s i j‖ ≤ 300) (hbh : ∀ i j, ‖h i j‖ ≤ 300)
    (hl : 10000 ≤ h.det.re) (hU : ‖s.det‖ ≤ 331 / 1000 * h.det.re) :
    ‖S.det‖ / H.det.re < 5183 / 15625 := by
  have hS := (norm_le_norm_sub_add S.det s.det).trans (add_le_add (det3_error hs hbs) hU)
  have hH := (Complex.abs_re_le_norm (H.det - h.det)).trans (det3_error hh hbh)
  rw [Complex.sub_re] at hH
  have hlow := (abs_le.mp hH).1
  rw [div_lt_iff₀ (show 0 < H.det.re by linarith only [hl, hlow])]
  linarith only [hS, hl, hlow]

end RSFBase
