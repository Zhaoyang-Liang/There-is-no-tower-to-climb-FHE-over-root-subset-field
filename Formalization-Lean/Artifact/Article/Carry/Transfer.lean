import Artifact.Article.Carry.CarryTest
import Artifact.Support.Probability.TotalVariation

/-! # Conditional deviations from uniformity (n:lem:transfer)

The secret is fixed throughout. We condition on exactly the triple of
numerator offset, multiplier and lower digit. All three may be correlated
with the upper digit. There is no resampling of a previously used row.
-/

noncomputable section
namespace RSF.Carry
open RSFBase RSFBase.HomomorphicEncryption DiscreteLaw Module Set

variable {R Ω : Type*} [CommRing R] {q d k m : ℕ} {h : k ≤ m}
    {B S : Basis (powersetCard (Fin m) k) ℤ R}

/-- Both entry formulas are covered by letting d be q or Pq.
The first component can be any centered function of the sample. -/
theorem transfer (H : BasisArithmetic h B S) (hq : Odd q) (hd : Odd d)
    (Q : ℕ) (s : R) (p : PMF Ω) (C₀ A A₀ D W : Ω → R)
    (U : Ω → R ⧸ Ideal.span {(q:R)})
    (h₀ : ∀ ω, BasisCentered B q (C₀ ω))
    (hA : ∀ ω ∈ p.support, ((d*q : ℕ) : R) ∣
      A ω - (A₀ ω + (d:R)*basisCenteredLift B q (U ω))) :
    let _ := residueFintype B hq.pos
    let π := Ideal.Quotient.mk (Ideal.span {(q:R)})
    let Z := fun ω => (D ω,W ω,A₀ ω)
    let δ := fun z : R × R × R => penalty ((given p Z z).map U) (π z.2.1)
    let c := fun ω => (C₀ ω,basisCenter B q (projectRow B 1 d (D ω + W ω * A ω)))
    ∃ u : Ω → R, (∀ ω, phase s (c ω) = decrypt B q s (c ω) + (q:R)*u ω) ∧
      ∀ z, margin k < z →
        prob p (valid B S q Q s c ∩ large (fun ω => S.equivFun (u ω)) z) ≤
          bestBound q (rows (carryMatrix B S s)) (threshold z (margin k)) +
            avg (p.map Z) δ := by
  intro inst π Z δ c
  let _ : NeZero q := ⟨hq.pos.ne'⟩
  obtain ⟨u,he,hr,_⟩ := both_residuals H hq Q s c h₀
  refine ⟨u,he,fun z hz => ?_⟩
  let Y := fun ω => π (c ω).2
  let offset := fun z : R × R × R => π (projectRow B 1 d (z.1 + z.2.1 * z.2.2))
  let multiplier := fun z : R × R × R => π z.2.1
  have ht : ∀ ω ∈ p.support, Y ω = offset (Z ω) + multiplier (Z ω) * U ω :=
    fun ω hω => residue_upper_digit B hd (D ω) (W ω) (U ω) (hA ω hω)
  have hx : ∀ ω, BasisCentered B q (c ω).2 := fun _ => basisCenter_bound B hq _
  have hb := test_covers B hq p (fun ω => (c ω).2) hx inter_subset_left hr z
  have hd' := (sub_pos.mpr hz).trans (threshold_gt z (margin k))
  exact hb.trans ((affine_average p Z U Y offset multiplier ht _).trans
    (add_le_add_left (test_uniform B hq.pos hd') _))

/-- If every conditional upper digit is uniform when the multiplier is a unit,
the expected loss reduces to the original probability of a nonunit. -/
theorem transfer_uniform_loss {I : Type*} [Finite I] (B : Basis I ℤ R)
    (hq : 0 < q) (p : PMF Ω) (D W A₀ : Ω → R) (U : Ω → R ⧸ Ideal.span {(q:R)}) :
    let _ := residueFintype B hq
    let π := Ideal.Quotient.mk (Ideal.span {(q:R)})
    let Z := fun ω => (D ω,W ω,A₀ ω)
    (∀ z ∈ (p.map Z).support, IsUnit (π z.2.1) →
      (given p Z z).map U = PMF.uniformOfFintype _) →
    avg (p.map Z) (fun z => penalty ((given p Z z).map U) (π z.2.1)) =
      prob p {ω | ¬IsUnit (π (W ω))} := by
  intro inst π Z hu
  rw [avg_penalty_uniform _ _ _ hu, prob_map]
  rfl

end RSF.Carry
