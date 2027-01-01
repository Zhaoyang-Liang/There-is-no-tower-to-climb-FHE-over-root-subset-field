import Artifact.Support.HomomorphicEncryption.EntryPhase

/-! # Adding a pair whose phase is a fixed error -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module Matrix

variable {R ι : Type*} [CommRing R] (b : Basis ι ℤ R) {q : ℕ}

section Finite
variable [Finite ι]

/-- Add the pair (−as + e, a) and center both components modulo q. -/
def addZeroPair (q : ℕ) (s : R) (c : R × R) (e a : R) : R × R :=
  reducePair (basisReduction b) q (c + publicKey (basisReduction b) q s a e)

/-- Modulo the output modulus this is exactly translation of the mask. -/
theorem addZeroPair_snd (q : ℕ) (s : R) (c : R × R) (e a : R) :
    let π := Ideal.Quotient.mk (Ideal.span {(q : R)})
    π (addZeroPair b q s c e a).2 = π c.2 + π a := by
  intro π
  simp only [π, addZeroPair, publicKey, reducePair, Prod.snd_add,
    basisReduction_apply, mk_basisCenter, map_add]

/-- The centered phase does not depend on the mask at all. -/
theorem decrypt_addZeroPair (q : ℕ) (s : R) (c : R × R) (e a : R) :
    decrypt b q s (addZeroPair b q s c e a) = basisCenter b q (decrypt b q s c + e) := by
  apply basisCenter_eq_of_dvd
  apply (residue_eq_iff q _ _).mp
  rw [addZeroPair, (residue_eq_iff q _ _).mpr (phase_reducePair _ _ _ _), phase_add,
    map_add, (residue_eq_iff q _ _).mpr (publicKey_phase _ _ _ _ _), map_add,
    decrypt, mk_basisCenter]

end Finite

variable [Fintype ι] (C : Basis ι ℤ R) {B T : ℝ}

/-- A strict margin before adding e excludes recentering, for every mask. -/
theorem decrypt_addZeroPair_of_margin (hq : Odd q) (s : R) (c : R × R) (e a : R)
    (he : ‖b.equivFun e‖ ≤ B) (hm : ‖b.equivFun (decrypt b q s c)‖ + B < (q : ℝ) / 2) :
    decrypt b q s (addZeroPair b q s c e a) = decrypt b q s c + e := by
  rw [decrypt_addZeroPair]
  apply basisCenter_eq_self b hq
  rw [BasisCentered.iff_norm_lt b hq.pos, map_add]
  exact (norm_add_le _ _).trans_lt ((add_le_add_right he _).trans_lt hm)

/-- In a second integral basis the change in the normalized phase is exactly
the coefficient vector of e divided by q. -/
theorem normalizedPhase_addZeroPair (hq : Odd q) (s : R) (c : R × R) (e a : R)
    (he : ‖b.equivFun e‖ ≤ B) (hm : ‖b.equivFun (decrypt b q s c)‖ + B < (q : ℝ) / 2) :
    normalizedPhase (C.toMatrix b) q (b.repr (decrypt b q s (addZeroPair b q s c e a))) -
      normalizedPhase (C.toMatrix b) q (b.repr (decrypt b q s c)) =
      fun i => (C.repr e i : ℝ) / q := by
  rw [decrypt_addZeroPair_of_margin b hq s c e a he hm]
  unfold normalizedPhase
  rw [Basis.toMatrix_mulVec_repr b C, Basis.toMatrix_mulVec_repr b C]
  funext i
  simp only [map_add, Finsupp.add_apply, Int.cast_add, Int.cast_natCast,
    Pi.sub_apply, add_div, add_sub_cancel_left]

/-- Any bound for e in the second basis transfers to the normalized phase. -/
theorem norm_normalizedPhase_addZeroPair (hq : Odd q) (s : R) (c : R × R) (e a : R)
    (he : ‖b.equivFun e‖ ≤ B) (hm : ‖b.equivFun (decrypt b q s c)‖ + B < (q : ℝ) / 2)
    (hC : ‖C.equivFun e‖ ≤ T) :
    ‖normalizedPhase (C.toMatrix b) q (b.repr (decrypt b q s (addZeroPair b q s c e a))) -
      normalizedPhase (C.toMatrix b) q (b.repr (decrypt b q s c))‖ ≤ T / q := by
  have hT := (norm_nonneg _).trans hC
  rw [normalizedPhase_addZeroPair b C hq s c e a he hm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [norm_div, Real.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hi := (norm_le_pi_norm (C.equivFun e) i).trans hC
  simpa only [Basis.equivFun_apply, Real.norm_eq_abs, Int.norm_eq_abs] using hi

end RSFBase.HomomorphicEncryption
