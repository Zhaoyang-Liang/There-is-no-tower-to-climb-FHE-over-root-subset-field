import Artifact.Article.Arithmetic.ProductBound
import Artifact.Support.Analysis.VandermondeHeight
import Artifact.Support.Analysis.CoeffL1
import Artifact.Support.HomomorphicEncryption.EntryPhase

/-! # Deterministic no-wrap criterion for the raised modulus -/

namespace RSF
open Module Set RSFBase RSFBase.HomomorphicEncryption Matrix

variable {m k q Q : ℕ} {R : Type*} [CommRing R] {h : k ≤ m}
variable {B S : Basis (powersetCard (Fin m) k) ℤ R}

/-- Use the sharp mixed-basis product bound between the two integral
basis conversions. This gives 3^k instead of the coarser 4^k. -/
theorem BasisArithmetic.monomial_product_bound (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    (s x : R) :
    coefficientHeight (B.equivFun (s * x)) ≤
      (3 : ℤ)^k * (k.factorial : ℤ)^2 * (m : ℤ)^(k.choose 2) *
        (∑ J, |B.equivFun s J|) * coefficientHeight (B.equivFun x) := by
  have hn := coefficientHeight_nonneg (B.equivFun x)
  refine (coefficientHeight_le_of_vandermonde_mul h _ _ (H.conversion (s * x))).trans ?_
  refine (mul_le_mul_of_nonneg_left (H.product_bound hm s x) (by positivity)).trans ?_
  have hs := sum_abs_change_le h _ _ (H.conversion s)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
      (by positivity : (0 : ℤ) ≤ k.factorial * (3 : ℤ)^k)) hn)
    (by positivity : (0 : ℤ) ≤ (m : ℤ)^(k.choose 2))).trans ?_
  exact le_of_eq (by ring)

private theorem centered_height {ι : Type*} [Fintype ι] (b : Basis ι ℤ R)
    (hq : 0 < q) {x : R} (hx : BasisCentered b q x) :
    2 * coefficientHeight (b.equivFun x) < (q : ℤ) := by
  have hb : coefficientHeight (b.equivFun x) ≤ ((q : ℤ) - 1) / 2 := by
    apply coefficientHeight_le (by omega)
    intro i
    have hi : 2 * |b.equivFun x i| < (q : ℤ) := hx i
    omega
  omega

/-- A sufficient condition for all centered pairs. The modulus inequality is
written after clearing q, so no real-to-integer rounding occurs. -/
theorem BasisArithmetic.phase_centered (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    (hq : 0 < q) (s : R) (c : R × R) (h₀ : BasisCentered B q c.1) (h₁ : BasisCentered B q c.2)
    (hQ : (q : ℤ) * (1 + (3 : ℤ)^k * (k.factorial : ℤ)^2 * (m : ℤ)^(k.choose 2) *
      ∑ J, |B.equivFun s J|) ≤ (Q : ℤ)) :
    BasisCentered B Q (phase s c) := by
  let a := (3 : ℤ)^k * (k.factorial : ℤ)^2 * (m : ℤ)^(k.choose 2) * ∑ J, |B.equivFun s J|
  have ha : 0 ≤ a := by unfold a; positivity
  have ha₁ := mul_le_mul_of_nonneg_left (centered_height B hq h₁).le ha
  have h₀' := centered_height B hq h₀
  have he : 2 * (coefficientHeight (B.equivFun c.1) + a * coefficientHeight (B.equivFun c.2)) <
      (q : ℤ) * (1 + a) := by linarith
  intro J
  change 2 * |B.equivFun (c.1 + c.2 * s) J| < (Q : ℤ)
  rw [mul_comm c.2, map_add, Pi.add_apply]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_le_coefficientHeight _ J) ((abs_le_coefficientHeight _ J).trans
      (H.monomial_product_bound hm s c.2)))) (by decide : (0 : ℤ) ≤ 2)) ?_
  exact he.trans_le hQ

/-- The improved 3^k criterion for the actual left-multiplication matrix. -/
theorem BasisArithmetic.no_wrap_three (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    (hq : 0 < q) (s : R) (c : R × R) (h₀ : BasisCentered B q c.1) (h₁ : BasisCentered B q c.2)
    (hQ : 1 + (3 : ℝ)^k * (k.factorial : ℝ)^2 * (m : ℝ)^(k.choose 2) *
      (∑ J, |(B.equivFun s J : ℝ)|) ≤ (Q : ℝ) / q) :
    ‖(B.repr c.1 : powersetCard (Fin m) k → ℤ) + Algebra.leftMulMatrix B s *ᵥ B.repr c.2‖ <
      (Q : ℝ) / 2 := by
  have hsize : (q : ℤ) * (1 + (3 : ℤ)^k * (k.factorial : ℤ)^2 * (m : ℤ)^(k.choose 2) *
      ∑ J, |B.equivFun s J|) ≤ (Q : ℤ) := by
    rw [le_div_iff₀' (by positivity : 0 < (q : ℝ))] at hQ
    exact_mod_cast hQ
  have hQpos : 0 < Q := by
    have hh : (0 : ℤ) < Q := lt_of_lt_of_le (by positivity) hsize
    omega
  have hc := H.phase_centered hm hq s c h₀ h₁ hsize
  rw [BasisCentered.iff_norm_lt B hQpos] at hc
  rw [Algebra.leftMulMatrix_mulVec_repr, mul_comm s]
  simpa only [phase, map_add, Basis.equivFun_apply, Finsupp.coe_add] using hc

/-- The stated 4^k criterion for the actual left-multiplication matrix. -/
theorem BasisArithmetic.no_wrap (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    (hq : 0 < q) (s : R) (c : R × R) (h₀ : BasisCentered B q c.1) (h₁ : BasisCentered B q c.2)
    (hQ : 1 + (4 : ℝ)^k * (k.factorial : ℝ)^2 * (m : ℝ)^(k.choose 2) *
      (∑ J, |(B.equivFun s J : ℝ)|) ≤ (Q : ℝ) / q) :
    ‖(B.repr c.1 : powersetCard (Fin m) k → ℤ) + Algebra.leftMulMatrix B s *ᵥ B.repr c.2‖ <
      (Q : ℝ) / 2 := by
  apply H.no_wrap_three hm hq s c h₀ h₁
  refine le_trans ?_ hQ
  gcongr
  norm_num

end RSF
