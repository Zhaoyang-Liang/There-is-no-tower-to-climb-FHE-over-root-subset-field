import Artifact.Support.LinearAlgebra.SparseColumns
import Mathlib.Analysis.MeanInequalities

/-! # Constant tuples attain the largest row norm of a product matrix -/

namespace RSFBase
open Matrix
open scoped Matrix.Norms.L2Operator

variable {𝕜 ι τ : Type*} [RCLike 𝕜] {k : ℕ} (H : ι → τ → 𝕜) (D : τ → 𝕜)

/-- The k-th power of each squared entry is the product of the corresponding
squared entries in constant rows. This identity needs no division hypothesis. -/
theorem tuple_entry_sq_pow (I : Fin k → ι) (T : τ) :
    let E := Matrix.of fun (J : Fin k → ι) (U : τ) => (∏ a, H (J a) U) / D U
    (‖E I T‖ ^ 2) ^ k = ∏ a, ‖E (fun _ => I a) T‖ ^ 2 := by
  intro E
  simp only [E, Matrix.of_apply, norm_div, norm_prod, norm_pow, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow, Finset.prod_div_distrib, div_pow, pow_right_comm _ 2 k]

/-- AM-GM bounds an arbitrary entry by the average over the k constant rows. -/
theorem tuple_entry_sq_le_avg (hk : 0 < k) (I : Fin k → ι) (T : τ) :
    let E := Matrix.of fun (J : Fin k → ι) (U : τ) => (∏ a, H (J a) U) / D U
    ‖E I T‖ ^ 2 ≤ (∑ a, ‖E (fun _ => I a) T‖ ^ 2) / k := by
  intro E
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin k => (1 : ℝ))
    (fun a => ‖E (fun _ => I a) T‖ ^ 2) (fun _ _ => zero_le_one) (by simpa)
      (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have he : (‖E I T‖ ^ 2) ^ k = ∏ a, ‖E (fun _ => I a) T‖ ^ 2 :=
    tuple_entry_sq_pow H D I T
  rwa [← he, Real.pow_rpow_inv_natCast (sq_nonneg _) hk.ne'] at h

variable [Fintype τ]

/-- Sum the entrywise AM-GM estimate over all columns. -/
theorem tuple_row_sq_le_avg (hk : 0 < k) (I : Fin k → ι) :
    let E := Matrix.of fun (J : Fin k → ι) (T : τ) => (∏ a, H (J a) T) / D T
    (∑ T, ‖E I T‖ ^ 2) ≤ (∑ a, ∑ T, ‖E (fun _ => I a) T‖ ^ 2) / k := by
  intro E
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_le_sum fun T _ => tuple_entry_sq_le_avg H D hk I T

variable [Fintype ι] [Nonempty ι]

/-- Some constant tuple attains the maximum Euclidean row norm. -/
theorem exists_max_const_tuple_row (hk : 0 < k) :
    let E := Matrix.of fun (I : Fin k → ι) (T : τ) => (∏ a, H (I a) T) / D T
    ∃ i : ι, ∀ I, (∑ T, ‖E I T‖ ^ 2) ≤ ∑ T, ‖E (fun _ => i) T‖ ^ 2 := by
  intro E
  let r := fun i : ι => ∑ T, ‖E (fun _ => i) T‖ ^ 2
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  refine ⟨i, fun I => (tuple_row_sq_le_avg H D hk I).trans ?_⟩
  change (∑ a, r (I a)) / (k : ℝ) ≤ r i
  rw [div_le_iff₀ (by exact_mod_cast hk), mul_comm]
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun a => r (I a)) (r i)
      (fun a _ => hi (I a) (Finset.mem_univ _))

/-- With each column supported on at most b labels, the squared operator
norm lies between the largest constant row's squared norm and b^k times it. -/
theorem l2_opNorm_sq_tuple_rows_bounds [DecidableEq τ] (hk : 0 < k)
    (s : τ → Finset ι) {b : ℕ} (hb : ∀ T, (s T).card ≤ b)
    (hs : ∀ i T, i ∉ s T → H i T = 0) :
    let E := Matrix.of fun (I : Fin k → ι) (T : τ) => (∏ a, H (I a) T) / D T
    ∃ i : ι, (∀ I, (∑ T, ‖E I T‖ ^ 2) ≤ ∑ T, ‖E (fun _ => i) T‖ ^ 2) ∧
      (∑ T, ‖E (fun _ => i) T‖ ^ 2) ≤ ‖E‖ ^ 2 ∧
      ‖E‖ ^ 2 ≤ (b : ℝ) ^ k * ∑ T, ‖E (fun _ => i) T‖ ^ 2 := by
  intro E
  let S := fun T => Fintype.piFinset (fun _ : Fin k => s T)
  have hc (T : τ) : (S T).card ≤ b ^ k := by
    rw [show S T = _ from rfl, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact Nat.pow_le_pow_left (hb T) k
  have hS (I : Fin k → ι) (T : τ) (h : I ∉ S T) : E I T = 0 := by
    obtain ⟨a, ha⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr h)
    change (∏ a, H (I a) T) / D T = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (hs (I a) T ha), zero_div]
  obtain ⟨i, hi⟩ := exists_max_const_tuple_row H D hk
  refine ⟨i, hi, ?_⟩
  simpa only [Nat.cast_pow] using
    l2_opNorm_sq_bounds_of_max_row E S hc hS (fun _ => i) hi

end RSFBase
