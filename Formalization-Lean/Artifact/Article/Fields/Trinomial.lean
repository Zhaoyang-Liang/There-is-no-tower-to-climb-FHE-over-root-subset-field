import Artifact.Support.Polynomial.OutsideUnitDisk
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith

/-! # The rational trinomial family -/

noncomputable section
namespace RSF
open Polynomial

def trinomial (m : ℕ) : ℚ[X] := X ^ m - X + C 2

theorem trinomial_degree {m : ℕ} (hm : 2 ≤ m) :
    (trinomial m).natDegree = m := by
  unfold trinomial
  rw [natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X, natDegree_X_pow]
  exact hm

/-- The complex equation used for the location and irreducibility arguments. -/
theorem norm_root_gt_one {m : ℕ} {z : ℂ} (hz : z ^ m - z + 2 = 0) : 1 < ‖z‖ := by
  by_contra! h
  have he : 2 - z = -(z ^ m) := by linear_combination hz
  have hn : ‖2 - z‖ ≤ 1 := by
    rw [he, norm_neg, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) h
  have hr := (Complex.re_le_norm (2 - z)).trans hn
  norm_num at hr
  have hre : z.re = 1 := by linarith [(Complex.re_le_norm z).trans h]
  have hi : z.im = 0 := by
    have hsq := pow_le_one₀ (n := 2) (norm_nonneg z) h
    rw [Complex.sq_norm, Complex.normSq_apply, hre] at hsq
    nlinarith [sq_nonneg z.im]
  have h1 : z = 1 := Complex.ext (by simpa using hre) (by simpa using hi)
  rw [h1] at hz
  norm_num at hz

/-- Integer model used for reduction at finite places and for the integral bases. -/
def intTrinomial (m : ℕ) : ℤ[X] := X ^ m - X + C 2

theorem intTrinomial_map (m : ℕ) :
    (intTrinomial m).map (algebraMap ℤ ℚ) = trinomial m := by
  unfold intTrinomial trinomial
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]

theorem intTrinomial_degree {m : ℕ} (hm : 2 ≤ m) :
    (intTrinomial m).natDegree = m := by
  rw [← natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
    intTrinomial_map, trinomial_degree hm]

theorem intTrinomial_monic {m : ℕ} (hm : 2 ≤ m) : (intTrinomial m).Monic := by
  unfold intTrinomial
  have hm1 : 1 < m := hm
  apply Monic.add_of_left
  · apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hm1
  · apply lt_of_le_of_lt degree_C_le
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    · exact_mod_cast (show 0 < m by omega)
    · rw [degree_X, degree_X_pow]
      exact_mod_cast hm1

/-- Irreducibility holds for all exponents at least two, without a parity condition. -/
theorem trinomial_irreducible {m : ℕ} (hm : 2 ≤ m) : Irreducible (trinomial m) := by
  let p := intTrinomial m
  have hp : p.Monic := intTrinomial_monic hm
  have hc : Irreducible (p.coeff 0) := by
    have h0 : m ≠ 0 := by omega
    have he : p.coeff 0 = 2 := by simp [p, intTrinomial, coeff_zero_eq_eval_zero, h0]
    rw [he]
    exact Int.prime_two.irreducible
  have hr (z : ℂ) (hz : aeval z p = 0) : 1 < ‖z‖ := by
    apply norm_root_gt_one (m := m)
    simp only [p, intTrinomial, map_add, map_sub, map_pow, aeval_X, aeval_C] at hz
    norm_num at hz
    exact hz
  have h := RSFBase.irreducible_rat_of_roots_outside hp hc hr
  rw [← intTrinomial_map]
  exact h

end RSF
