import Artifact.Support.Analysis.RadialProducts
import Artifact.Support.RootSubsetFields.TupleDerivative

/-! # Squared constant entries in terms of radial weights -/

namespace RootSubsetFields
open RSFBase Polynomial

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {k : ℕ} {α : ι → 𝕜} (hinj : Function.Injective α) (hk : 2 ≤ k)
    (T : Set.powersetCard ι k) {i : ι} (hi : i ∈ T.val)
    (t : Fin (k - 1) ↪ ι) (ht : Finset.univ.map t = T.val.erase i)

include hinj hk hi ht

/-- Write the squared entry using the fourth power of each unordered pair
distance and the product of individual derivative ratios. -/
theorem norm_sq_tupleExtension_const_eq :
    let f := subsetPoly α Finset.univ
    ‖tupleExtension k α (fun _ => i) T‖ ^ 2 =
      (∏ j ∈ T.val, ‖f.derivative.eval (α i)‖ / ‖f.derivative.eval (α j)‖) ^ 2 *
        ((∏ b, ∏ a ∈ Finset.Iio b, ‖α (t b) - α (t a)‖ ^ 4) /
          (∏ a, ‖α (t a) - α i‖) ^ (2 * (k - 2))) := by
  intro f
  have h := norm_tupleExtension_const_eq hinj hk T hi
  dsimp only at h
  have hp : (∏ j ∈ T.val.erase i, ‖α i - α j‖) = ∏ a, ‖α (t a) - α i‖ := by
    rw [← ht, Finset.prod_map]
    exact Finset.prod_congr rfl fun _ _ => norm_sub_rev _ _
  rw [h, mul_pow, Finset.prod_div_distrib, Finset.prod_const,
    show T.val.card = k from T.property, hp]
  congr 1
  rw [div_pow, sq_prod_distances_eq α t _ ht, ← pow_mul, Nat.mul_comm (k - 2)]

/-- Increasing radii and an upper bound on the derivative ratios yield the
upper bound for one summand in the squared constant row norm. -/
theorem norm_sq_tupleExtension_const_le (C : ℝ) (hC : 0 < C)
    (hder : let f := subsetPoly α Finset.univ
            ∀ j ∈ T.val, ‖f.derivative.eval (α i)‖ ≤ C * ‖f.derivative.eval (α j)‖)
    (hs : Monotone fun a => ‖α (t a) - α i‖) :
    ‖tupleExtension k α (fun _ => i) T‖ ^ 2 ≤
      C ^ (2 * k) * 2 ^ (2 * ((k - 1) * (k - 2))) *
        ∏ a, radialWeight k a.val ‖α (t a) - α i‖ := by
  let f := subsetPoly α Finset.univ
  have hr :
      (∏ j ∈ T.val, ‖f.derivative.eval (α i)‖ / ‖f.derivative.eval (α j)‖) ^ 2 ≤
        C ^ (2 * k) := by
    rw [Nat.mul_comm 2 k, pow_mul]
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ =>
      div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ 2
    rw [show C ^ k = ∏ _j ∈ T.val, C by rw [Finset.prod_const, show T.val.card = k from T.property]]
    refine Finset.prod_le_prod (fun _ _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
      fun j hj => ?_
    exact (div_le_iff₀ (norm_pos_iff.mpr
      (eval_derivative_subsetPoly_ne_zero hinj _ (Finset.mem_univ j)))).mpr (hder j hj)
  have h := norm_sq_tupleExtension_const_eq hinj hk T hi t ht
  dsimp only at h
  rw [h, mul_assoc]
  refine mul_le_mul hr (pair_radialWeight_upper (fun a => α (t a)) (α i) hs) ?_ (by positivity)
  exact div_nonneg (Finset.prod_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
    (pow_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) _)

/-- A separated selection gives a matching lower bound. No monotonicity
of the radii is needed in this direction. -/
theorem le_norm_sq_tupleExtension_const (C : ℝ) (hC : 0 < C)
    (hder : let f := subsetPoly α Finset.univ
            ∀ j ∈ T.val, C * ‖f.derivative.eval (α j)‖ ≤ ‖f.derivative.eval (α i)‖)
    (δ : ℝ) (hδ : 0 < δ) (hs : ∀ a b, a < b →
      δ * ‖α (t b) - α i‖ ≤ ‖α (t b) - α (t a)‖) :
    C ^ (2 * k) * δ ^ (2 * ((k - 1) * (k - 2))) *
      (∏ a, radialWeight k a.val ‖α (t a) - α i‖) ≤
      ‖tupleExtension k α (fun _ => i) T‖ ^ 2 := by
  let f := subsetPoly α Finset.univ
  have hr : C ^ (2 * k) ≤
      (∏ j ∈ T.val, ‖f.derivative.eval (α i)‖ / ‖f.derivative.eval (α j)‖) ^ 2 := by
    rw [Nat.mul_comm 2 k, pow_mul]
    refine pow_le_pow_left₀ (pow_nonneg hC.le _) ?_ 2
    rw [show C ^ k = ∏ _j ∈ T.val, C by rw [Finset.prod_const, show T.val.card = k from T.property]]
    refine Finset.prod_le_prod (fun _ _ => hC.le) fun j hj => ?_
    exact (le_div_iff₀ (norm_pos_iff.mpr
      (eval_derivative_subsetPoly_ne_zero hinj _ (Finset.mem_univ j)))).mpr (hder j hj)
  have h := norm_sq_tupleExtension_const_eq hinj hk T hi t ht
  dsimp only at h
  rw [h, mul_assoc]
  refine mul_le_mul hr (pair_radialWeight_lower (fun a => α (t a)) (α i) δ hδ hs)
    ?_ (sq_nonneg _)
  exact mul_nonneg (pow_nonneg hδ.le _) (Finset.prod_nonneg fun _ _ =>
    radialWeight_nonneg _ _ (norm_nonneg _))

end RootSubsetFields
