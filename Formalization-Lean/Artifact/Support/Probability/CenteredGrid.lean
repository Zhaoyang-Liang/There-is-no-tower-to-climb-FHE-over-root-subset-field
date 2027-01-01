import Artifact.Support.Probability.EvenMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev

/-! # The uniform midpoint grid of an interval of length one

When p is odd this is the centered residue system divided by p.
All statements include p = 1.
-/

noncomputable section
namespace RSFBase
open Real
variable {p : ℕ}

def midpoint (i : Fin p) : ℝ := ((i.val : ℝ) - (p - 1:ℝ)/2) / p
def uniformWeight (_ : Fin p) : ℝ := 1 / (p:ℝ)
def gridVariance (p : ℕ) : ℝ := (1 - 1 / (p:ℝ)^2) / 12

theorem midpoint_rev (i : Fin p) : midpoint i.rev = -midpoint i := by
  have h : (i.rev.val : ℝ) + i.val + 1 = p := by
    exact_mod_cast (show i.rev.val + i.val + 1 = p by simp only [Fin.val_rev]; omega)
  rw [midpoint, midpoint, ← neg_div]
  congr 1
  linarith

theorem weight_sum (hp : 0 < p) : ∑ i : Fin p, uniformWeight i = 1 := by
  simp [uniformWeight, (by positivity : (p:ℝ) ≠ 0)]

theorem gridVariance_nonneg (hp : 0 < p) : 0 ≤ gridVariance p := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ h))) (by norm_num)

theorem midpoint_sq (i : Fin p) : midpoint i ^ 2 ≤ 3 * gridVariance p := by
  have h₁ : (i.val:ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
  have h₀ : (0:ℝ) ≤ i.val := by positivity
  have hp : (0:ℝ) < p := by linarith
  rw [midpoint, gridVariance, div_pow]
  field_simp
  nlinarith [mul_nonneg h₀ (show 0 ≤ (p:ℝ) - i.val - 1 by linarith)]

private theorem sum_shifted_squares (n : ℕ) (c : ℝ) :
    (∑ i ∈ Finset.range n, ((i:ℝ)-c)^2) =
      (n:ℝ) * (n-1:ℝ)*(2*n-1:ℝ)/6 - c*(n:ℝ)*(n-1:ℝ) + n*c^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem midpoint_second (hp : 0 < p) :
    evenMoment (uniformWeight (p := p)) midpoint 1 = gridVariance p := by
  simp only [evenMoment, uniformWeight, midpoint, mul_one, div_pow, ← Finset.mul_sum,
    ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ) - (p-1:ℝ)/2)^2), sum_shifted_squares,
    gridVariance]
  field_simp
  ring

theorem midpoint_moments (hp : 0 < p) (n : ℕ) :
    evenMoment (uniformWeight (p := p)) midpoint n ≤ evenMajorant (gridVariance p) n :=
  even_of_bounded (fun _ => by unfold uniformWeight; positivity) (weight_sum hp)
    (gridVariance_nonneg hp) (midpoint_second hp).le midpoint_sq n

theorem midpoint_exp (p : ℕ) (t : ℝ) :
    (∑ i : Fin p, uniformWeight i * exp (t*midpoint i)) = symmetricMGF uniformWeight
      (midpoint (p := p)) t := by
  have he : (∑ i : Fin p, uniformWeight i * exp (-(t*midpoint i))) =
      ∑ i : Fin p, uniformWeight i * exp (t*midpoint i) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [uniformWeight, midpoint_rev]
  simp only [symmetricMGF, cosh_eq, ← mul_div_assoc, mul_add, ← Finset.sum_div,
    Finset.sum_add_distrib, he]
  ring

end RSFBase
