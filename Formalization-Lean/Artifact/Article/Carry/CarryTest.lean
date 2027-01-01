import Artifact.Article.Carry.GaussianCarry
import Artifact.Support.Probability.PMFAverage

/-! # A single test on the residue of the second component

Both tail bounds hold for this same set of residues. An arbitrary event
suffices in place of validity if it implies validity on the support.
-/

noncomputable section
namespace RSF.Carry
open RSFBase RSFBase.HomomorphicEncryption RSFBase.NoiseAnalysis
open DiscreteLaw MeasureTheory ProbabilityTheory Module Set

variable {R I J Ω : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    [Fintype J] {q : ℕ} {b : J → I → ℝ} {d z c : ℝ}

/-- The test only inspects the quotient class, including for composite q. -/
def test (B : Basis I ℤ R) (q : ℕ) [NeZero q] (b : J → I → ℝ) (d : ℝ) :
    Set (R ⧸ Ideal.span {(q:R)}) :=
  basisIndices B q ⁻¹' ((fun x i => midpoint (x i)) ⁻¹' crosses b d)

theorem test_uniform (B : Basis I ℤ R) [NeZero q] (hq : 0 < q) (hd : 0 < d) :
    let _ := residueFintype B hq
    prob (PMF.uniformOfFintype _) (test B q b d) ≤ bestBound q b d := by
  intro inst
  let p := PMF.uniformOfFintype (I → Fin q)
  have ht : MeasurePreserving id p.toMeasure p.toMeasure := MeasurePreserving.id _
  obtain ⟨hi,hu⟩ := uniform_vector ht
  rw [test, ← prob_map, uniform_equiv, prob_eq_real _ (Set.toFinite _).measurableSet]
  exact grid_best hq hi hu b hd

omit [Fintype J] [DecidableEq I] in
theorem test_covers (B : Basis I ℤ R) [NeZero q] (hq : Odd q)
    (p : PMF Ω) (x : Ω → R) (hx : ∀ ω, BasisCentered B q (x ω))
    {A V : Set Ω} {H : Ω → J → ℤ} (hA : A ∩ p.support ⊆ V)
    (hr : residualBound V H b (fun ω => normalized B q (x ω)) c) (z : ℝ) :
    let π := Ideal.Quotient.mk (Ideal.span {(q:R)})
    prob p (A ∩ large H z) ≤ prob p ((fun ω => π (x ω)) ⁻¹' test B q b (threshold z c)) := by
  intro π
  refine prob_mono p (fun ω hω => ?_)
  have h := large_subset hr z (show ω ∈ V ∩ large H z from
    ⟨hA ⟨hω.1.1,hω.2⟩, hω.1.2⟩)
  change normalized B q (x ω) ∈ crosses b (threshold z c) at h
  rw [show normalized B q (x ω) = (fun i => midpoint (basisIndices B q (π (x ω)) i)) from
    funext (normalized_basisIndices B hq (hx ω))] at h
  exact h

theorem uniform_event (B : Basis I ℤ R) (hq : Odd q) (p : PMF Ω) (x : Ω → R)
    (hx : ∀ ω, BasisCentered B q (x ω)) {V : Set Ω} {H : Ω → J → ℤ}
    (hv : p.support ⊆ V) (hr : residualBound V H b (fun ω => normalized B q (x ω)) c)
    (hz : c < z) :
    let _ := residueFintype B hq.pos
    let π := Ideal.Quotient.mk (Ideal.span {(q:R)})
    p.map (fun ω => π (x ω)) = PMF.uniformOfFintype _ →
    prob p (large H z) ≤ bestBound q b (threshold z c) := by
  intro inst π hu
  let _ : NeZero q := ⟨hq.pos.ne'⟩
  have ha : univ ∩ p.support ⊆ V := by simpa using hv
  have he := test_covers B hq p x hx ha hr z
  dsimp only at he
  rw [univ_inter, ← prob_map, hu] at he
  exact he.trans (test_uniform B hq.pos ((sub_pos.mpr hz).trans (threshold_gt z c)))

end RSF.Carry
