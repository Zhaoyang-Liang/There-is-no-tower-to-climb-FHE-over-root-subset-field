import Artifact.Article.Carry.NoWrap
import Artifact.Support.Analysis.ChangeSupNorm
import Artifact.Support.HomomorphicEncryption.AddZeroPair

/-! # The effect of an added pair on the normalized Schur coordinates -/

namespace RSF
open Module Set Matrix RSFBase RSFBase.HomomorphicEncryption

variable {m k q Q : ℕ} {R : Type*} [CommRing R] {h : k ≤ m}
    {B S : Basis (powersetCard (Fin m) k) ℤ R}

/-- Under the no-wrap condition, validity of the new lift is independent of
the mask. The remaining test involves only the fixed input and e. -/
theorem BasisArithmetic.zeroPair_valid_iff (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    (hq : Odd q) (s : R) (c : R × R) (e a : R)
    (hQ : 1 + (4 : ℝ)^k * (k.factorial : ℝ)^2 * (m : ℝ)^(k.choose 2) *
      (∑ J, |(B.equivFun s J : ℝ)|) ≤ (Q : ℝ) / q) :
    let c' := addZeroPair B q s c e a
    let L := Algebra.leftMulMatrix B s
    let x := fun v : R => normalizedPhase (S.toMatrix B) q (B.repr v)
    (‖(B.repr c'.1 : powersetCard (Fin m) k → ℤ) + L *ᵥ B.repr c'.2‖ < (Q : ℝ) / 2 ∧
      ‖x (decrypt B q s c')‖ ≤ 1 / 8) ↔
      ‖x (basisCenter B q (decrypt B q s c + e))‖ ≤ 1 / 8 := by
  intro c' L x
  have hw := H.no_wrap hm hq.pos s c' (basisCenter_bound B hq _) (basisCenter_bound B hq _) hQ
  rw [and_iff_right hw]
  unfold c'
  rw [decrypt_addZeroPair]

/-- When adding the error cannot cross the centering boundary, the exact
coordinate change is R e / q and has maximum norm at most k! Bₑ / q. -/
theorem BasisArithmetic.zeroPair_change (H : BasisArithmetic h B S)
    (hq : Odd q) (s : R) (c : R × R) (e a : R) {Bₑ : ℝ}
    (he : ‖B.equivFun e‖ ≤ Bₑ)
    (hmargin : ‖B.equivFun (decrypt B q s c)‖ + Bₑ < (q : ℝ) / 2) :
    let c' := addZeroPair B q s c e a
    let x := fun v : R => normalizedPhase (S.toMatrix B) q (B.repr v)
    let δ := x (decrypt B q s c') - x (decrypt B q s c)
    δ = (fun i => (S.repr e i : ℝ) / q) ∧ ‖δ‖ ≤ (k.factorial : ℝ) * Bₑ / q := by
  have hS : ‖S.equivFun e‖ ≤ (k.factorial : ℝ) * Bₑ :=
    (norm_change_le_factorial h _ _ (H.conversion e)).trans
      (mul_le_mul_of_nonneg_left he (by positivity))
  exact ⟨normalizedPhase_addZeroPair B S hq s c e a he hmargin,
    norm_normalizedPhase_addZeroPair B S hq s c e a he hmargin hS⟩

end RSF
