import Artifact.Support.RootSubsetFields.TupleExtension

/-! # Derivatives and constant rows of the tuple extension -/

namespace RootSubsetFields
open Polynomial RSFBase

variable {ι K : Type*} [DecidableEq ι] [Field K] {k : ℕ}

/-- The derivative of a subset polynomial at one of its labelled roots. -/
theorem eval_derivative_subsetPoly (α : ι → K) (S : Finset ι) {i : ι} (hi : i ∈ S) :
    (subsetPoly α S).derivative.eval (α i) = ∏ j ∈ S.erase i, (α i - α j) := by
  rw [subsetPoly, ← Finset.mul_prod_erase _ _ hi, derivative_mul, derivative_X_sub_C]
  simp [eval_prod]

theorem eval_derivative_subsetPoly_ne_zero {α : ι → K} (hinj : Function.Injective α)
    (S : Finset ι) {i : ι} (hi : i ∈ S) : (subsetPoly α S).derivative.eval (α i) ≠ 0 := by
  rw [eval_derivative_subsetPoly α S hi]
  exact Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hj).1.symm)

variable [Fintype ι]

/-- At a selected root the product rule leaves only the derivative
of the selected factor times the value of the complementary factor. -/
theorem eval_derivative_mul_complementEval (α : ι → K) (T : Set.powersetCard ι k)
    {i : ι} (hi : i ∈ T.val) :
    (subsetPoly α T.val).derivative.eval (α i) * complementEval α i T =
      (subsetPoly α Finset.univ).derivative.eval (α i) := by
  have hzero : (subsetPoly α T.val).eval (α i) = 0 := by
    simp only [subsetPoly, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero hi (sub_self _)
  have hprod : subsetPoly α T.val * subsetPoly α T.valᶜ = subsetPoly α Finset.univ :=
    Finset.prod_mul_prod_compl _ _
  rw [← hprod, derivative_mul, eval_add, eval_mul, eval_mul, hzero, zero_mul, add_zero]
  rfl

theorem complementEval_eq_derivative_div {α : ι → K} (hinj : Function.Injective α)
    (T : Set.powersetCard ι k) {i : ι} (hi : i ∈ T.val) :
    complementEval α i T = (subsetPoly α Finset.univ).derivative.eval (α i) /
      (subsetPoly α T.val).derivative.eval (α i) := by
  rw [eq_div_iff (eval_derivative_subsetPoly_ne_zero hinj T.val hi), mul_comm]
  exact eval_derivative_mul_complementEval α T hi

variable {𝕜 : Type*} [RCLike 𝕜]

omit [Fintype ι] in
/-- Isolate the distances to a marked label. The ordered product over
the remaining labels counts each unordered pair twice. -/
theorem prod_norm_derivative_subsetPoly (α : ι → 𝕜) (S : Finset ι) {i : ι} (hi : i ∈ S) :
    ∏ j ∈ S, ‖(subsetPoly α S).derivative.eval (α j)‖ =
      (∏ j ∈ S.erase i, ‖α i - α j‖) ^ 2 *
        ∏ j ∈ S.erase i, ∏ l ∈ (S.erase i).erase j, ‖α j - α l‖ := by
  have h (j : ι) (hj : j ∈ S.erase i) :
      ‖(subsetPoly α S).derivative.eval (α j)‖ =
        ‖α i - α j‖ * ∏ l ∈ (S.erase i).erase j, ‖α j - α l‖ := by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
    rw [eval_derivative_subsetPoly α S hm, norm_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hi⟩),
      norm_sub_rev (α j), Finset.erase_right_comm]
  rw [← Finset.mul_prod_erase _ _ hi, eval_derivative_subsetPoly α S hi, norm_prod,
    Finset.prod_congr rfl h, Finset.prod_mul_distrib, ← mul_assoc, sq]

/-- Exact formula for the norm of a constant-row entry. The derivative
ratio is the only part involving labels outside the selected subset. -/
theorem norm_tupleExtension_const_eq {α : ι → 𝕜} (hinj : Function.Injective α)
    (hk : 2 ≤ k) (T : Set.powersetCard ι k) {i : ι} (hi : i ∈ T.val) :
    let f := subsetPoly α Finset.univ
    ‖tupleExtension k α (fun _ => i) T‖ =
      (‖f.derivative.eval (α i)‖ ^ k / (∏ j ∈ T.val, ‖f.derivative.eval (α j)‖)) *
      ((∏ j ∈ T.val.erase i, ∏ l ∈ (T.val.erase i).erase j, ‖α j - α l‖) /
        (∏ j ∈ T.val.erase i, ‖α i - α j‖) ^ (k - 2)) := by
  intro f
  let r := ∏ j ∈ T.val.erase i, ‖α i - α j‖
  have hr : ‖(subsetPoly α T.val).derivative.eval (α i)‖ = r := by
    rw [eval_derivative_subsetPoly α T.val hi, norm_prod]
  have hr0 : r ≠ 0 := hr ▸ norm_ne_zero_iff.mpr (eval_derivative_subsetPoly_ne_zero hinj T.val hi)
  have hf0 : (∏ j ∈ T.val, ‖f.derivative.eval (α j)‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ =>
      norm_ne_zero_iff.mpr (eval_derivative_subsetPoly_ne_zero hinj _ (Finset.mem_univ j))
  have hf (j : ι) (hj : j ∈ T.val) : ‖f.derivative.eval (α j)‖ =
      ‖(subsetPoly α T.val).derivative.eval (α j)‖ * ‖complementEval α j T‖ := by
    rw [← norm_mul, eval_derivative_mul_complementEval α T hj]
  have hp : r ^ k = r ^ 2 * r ^ (k - 2) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [tupleExtension_const, norm_div, norm_pow, ← prod_complementEval,
    div_mul_div_comm, div_eq_div_iff
      (norm_ne_zero_iff.mpr (by rw [prod_complementEval]; exact crossProduct_ne_zero hinj _))
      (mul_ne_zero hf0 (pow_ne_zero _ hr0)),
    Finset.prod_congr rfl hf, Finset.prod_mul_distrib, prod_norm_derivative_subsetPoly α T.val hi,
    hf i hi, hr, mul_pow, hp, norm_prod]
  unfold r
  ring

end RootSubsetFields
