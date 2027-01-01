import Artifact.Support.LinearAlgebra.AxisLayer
import Artifact.Support.LinearAlgebra.RowOperator

/-! # Euclidean operator norm of the axis layer -/

noncomputable section
namespace RSFBase
open Set Matrix
open scoped Matrix.Norms.L2Operator

variable {m a b : ℕ}

private theorem marked_ext {α β : Type*} {p : α → β → Prop}
    {x y : Σ s, Subtype (p s)} (h : x.1 = y.1) (hi : x.2.val = y.2.val) : x = y := by
  obtain ⟨s,i⟩ := x
  obtain ⟨t,j⟩ := y
  change s = t at h
  subst t
  exact congrArg (Sigma.mk s) (Subtype.ext hi)

/-- A marked element of a nonempty set becomes a marked missing element after removal. -/
def axisMarkedEquiv (m a : ℕ) :
    (Σ S : powersetCard (Fin m) (a + 1), ↥S.val) ≃
      (Σ S : powersetCard (Fin m) a, ↥S.valᶜ) where
  toFun p := ⟨axisErase p.1 p.2, p.2.val, Finset.mem_compl.mpr (Finset.notMem_erase _ _)⟩
  invFun p := ⟨axisInsert p.1 p.2, p.2.val, Finset.mem_insert_self _ _⟩
  left_inv p := marked_ext (p := fun S : powersetCard (Fin m) (a + 1) => fun i => i ∈ S.val)
    (Subtype.ext (Finset.insert_erase p.2.property)) rfl
  right_inv p := marked_ext (p := fun S : powersetCard (Fin m) a => fun i => i ∈ S.valᶜ)
    (Subtype.ext (Finset.erase_insert (Finset.mem_compl.mp p.2.property))) rfl

/-- Summing over all marked removals is summing over the possible insertions. -/
theorem sum_axisErase (f : powersetCard (Fin m) a → Fin m → ℝ) :
    (∑ S : powersetCard (Fin m) (a + 1), ∑ i : ↥S.val, f (axisErase S i) i.val) =
      ∑ S : powersetCard (Fin m) a, ∑ i : ↥S.valᶜ, f S i.val := by
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  exact Fintype.sum_equiv (axisMarkedEquiv m a) _ _ fun _ => rfl

/-- Each input has exactly b + 1 signed copies before normalization. -/
theorem sum_axisInsert (f : powersetCard (Fin m) (b + 1) → ℝ) :
    (∑ S : powersetCard (Fin m) b, ∑ i : ↥S.valᶜ, f (axisInsert S i)) =
      (b + 1 : ℝ) * ∑ S, f S := by
  calc
    _ = ∑ T : powersetCard (Fin m) (b + 1), ∑ _i : ↥T.val, f T := by
      rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
      exact Fintype.sum_equiv (axisMarkedEquiv m b).symm _ _ fun _ => rfl
    _ = _ := by simp [Finset.mul_sum]

private theorem sum_restrict {R : Type*} [AddCommMonoid R] (s : Finset (Fin m))
    (f : Fin m → R) (hf : ∀ j ∉ s, f j = 0) :
    (∑ j, f j) = ∑ j : ↥s, f j.val := by
  rw [← Finset.sum_subtype s (fun _ => Iff.rfl) f]
  exact (Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hf j hj)).symm

/-- Fix all indices except the one input column on which the matrix acts.
Repeated columns are zero, and the remaining columns carry insertion signs. -/
def axisSlice (u : powersetCard (Fin m) a × powersetCard (Fin m) (b + 1) → ℂ)
    (I : powersetCard (Fin m) a) (H : powersetCard (Fin m) b) (j : Fin m) : ℂ :=
  if hj : j ∈ H.valᶜ then (-1 : ℂ) ^ axisRank j H.val * u (I, axisInsert H ⟨j,hj⟩) else 0

theorem axisSlice_sum_sq (u : powersetCard (Fin m) a × powersetCard (Fin m) (b + 1) → ℂ)
    (I : powersetCard (Fin m) a) :
    (∑ H : powersetCard (Fin m) b, ∑ j, ‖axisSlice u I H j‖ ^ 2) =
      (b + 1 : ℝ) * ∑ T, ‖u (I,T)‖ ^ 2 := by
  rw [← sum_axisInsert (fun T => ‖u (I,T)‖ ^ 2)]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [sum_restrict H.valᶜ (fun j => ‖axisSlice u I H j‖ ^ 2)
    (fun j hj => by rw [axisSlice, dite_eq_right hj, norm_zero]; norm_num)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [axisSlice, dite_eq_left j.property, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]

/-- The inner sum in an axis layer is the ordinary matrix applied to one slice. -/
theorem axisLayer_mulVec_slice (A : Matrix (Fin m) (Fin m) ℂ)
    (u : powersetCard (Fin m) a × powersetCard (Fin m) (b + 1) → ℂ)
    (S : powersetCard (Fin m) (a + 1)) (H : powersetCard (Fin m) b) :
    (axisLayer a b A *ᵥ u) (S,H) =
      (∑ i : ↥S.val, (-1 : ℂ) ^ (a - axisRank i.val S.val) *
        (A *ᵥ axisSlice u (axisErase S i) H) i.val) /
      (Real.sqrt ((a + 1 : ℝ) * (b + 1 : ℝ)) : ℂ) := by
  rw [axisLayer_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec, dotProduct,
    sum_restrict H.valᶜ (fun j => A i.val j * axisSlice u (axisErase S i) H j)
      (fun j hj => by rw [axisSlice, dite_eq_right hj, mul_zero]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [axisSlice, dite_eq_left j.property, pow_add]
  ring

private theorem sq_norm_sum_le_card {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ Fintype.card ι * ∑ i, ‖z i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
    (fun i => ‖z i‖)

theorem axisLayer_coordinate_sq_le (A : Matrix (Fin m) (Fin m) ℂ)
    (u : powersetCard (Fin m) a × powersetCard (Fin m) (b + 1) → ℂ)
    (S : powersetCard (Fin m) (a + 1)) (H : powersetCard (Fin m) b) :
    ‖(axisLayer a b A *ᵥ u) (S,H)‖ ^ 2 ≤
      (∑ i : ↥S.val, ‖(A *ᵥ axisSlice u (axisErase S i) H) i.val‖ ^ 2) / (b + 1 : ℝ) := by
  rw [axisLayer_mulVec_slice, norm_div, div_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  refine (div_le_div_of_nonneg_right (sq_norm_sum_le_card _) (by positivity)).trans ?_
  simp only [Fintype.card_coe, powersetCard.card_eq, Nat.cast_add, Nat.cast_one, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [mul_div_mul_left _ _ (by positivity : (a + 1 : ℝ) ≠ 0)]

private theorem axisLayer_column_sum_sq_le (A : Matrix (Fin m) (Fin m) ℂ)
    (u : powersetCard (Fin m) a × powersetCard (Fin m) (b + 1) → ℂ)
    (H : powersetCard (Fin m) b) :
    (∑ S, ‖(axisLayer a b A *ᵥ u) (S,H)‖ ^ 2) ≤
      (∑ I, ‖A‖ ^ 2 * ∑ j, ‖axisSlice u I H j‖ ^ 2) / (b + 1 : ℝ) := by
  refine (Finset.sum_le_sum (fun S _ => axisLayer_coordinate_sq_le A u S H)).trans ?_
  rw [← Finset.sum_div, sum_axisErase (fun I i => ‖(A *ᵥ axisSlice u I H) i‖ ^ 2)]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun I _ => ?_)) (by positivity)
  have he := (l2_opNorm_le_iff_sum_sq A (norm_nonneg _)).mp le_rfl (axisSlice u I H)
  refine le_trans ?_ he
  exact Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
    (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

/-- The insertion and removal multiplicities cancel the two normalization
factors, leaving only the Euclidean operator norm of the original matrix. -/
theorem norm_axisLayer_le (a b : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖axisLayer a b A‖ ≤ ‖A‖ := by
  refine (l2_opNorm_le_iff_sum_sq _ (norm_nonneg _)).mpr fun u => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_le_sum (fun H _ => axisLayer_column_sum_sq_le A u H)).trans ?_
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← Finset.mul_sum, axisSlice_sum_sq, mul_left_comm, mul_div_cancel_left₀ _ (by positivity)]

end RSFBase
