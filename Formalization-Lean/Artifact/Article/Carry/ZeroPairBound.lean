import Artifact.Article.Carry.CarryTest
import Artifact.Article.Carry.ConditionalUniformity
import Artifact.Article.Carry.ZeroPair

/-! # Conditional carry tail after a fresh zero pair (n:prop:zeropair)

On the fixed history, one valid lift suffices: every mask gives the same
validity result. The probability is taken under the original conditional
law of that history, without dividing by a validity probability.
-/

noncomputable section
namespace RSF.Carry
open RSFBase RSFBase.HomomorphicEncryption DiscreteLaw Module Set Matrix

variable {R Ω : Type*} [CommRing R] {m k q Q : ℕ} {h : k ≤ m}
    {B S : Basis (powersetCard (Fin m) k) ℤ R}

theorem zero_pair_bound (H : BasisArithmetic h B S) (hm : 2 ≤ m) (hq : Odd q)
    (p : PMF Ω) (E : Set Ω) (hE : ∃ ω ∈ E, ω ∈ p.support)
    (s e : R) (c : Ω → R × R) (c₀ : R × R) (hc : ∀ ω ∈ E, c ω = c₀) (a : Ω → R)
    (hQ : 1 + (4 : ℝ)^k * (k.factorial : ℝ)^2 * (m : ℝ)^(k.choose 2) *
      (∑ J, |(B.equivFun s J : ℝ)|) ≤ (Q : ℝ) / q) :
    let _ := residueFintype B hq.pos
    let π := Ideal.Quotient.mk (Ideal.span {(q:R)})
    let r := p.filter E hE
    let y := fun ω => addZeroPair B q s (c ω) e (a ω)
    r.map (fun ω => π (a ω)) = PMF.uniformOfFintype _ →
      r.map (fun ω => π (y ω).2) = PMF.uniformOfFintype _ ∧
      (∀ ω ∈ E, ω ∈ valid B S q Q s y ↔
        ‖normalized S q (basisCenter B q (decrypt B q s c₀ + e))‖ ≤ 1/8) ∧
      ∃ u : Ω → R, (∀ ω, phase s (y ω) = decrypt B q s (y ω) + (q:R)*u ω) ∧
        ((∃ ω ∈ E, ω ∈ valid B S q Q s y) → ∀ z, margin k < z →
          prob r (large (fun ω => S.equivFun (u ω)) z) ≤
            bestBound q (rows (carryMatrix B S s)) (threshold z (margin k))) := by
  intro inst π r y ha
  have hu := (uniform_second_component B hq.pos p E hE s e c c₀ hc a).2 ha
  have hv (ω) (hω : ω ∈ E) : ω ∈ valid B S q Q s y ↔
      ‖normalized S q (basisCenter B q (decrypt B q s c₀ + e))‖ ≤ 1/8 := by
    have he := H.zeroPair_valid_iff hm hq s (c ω) e (a ω) hQ
    have hn (v : R) : normalizedPhase (S.toMatrix B) q (B.repr v) = normalized S q v := by
      funext i
      rw [normalizedPhase, Basis.toMatrix_mulVec_repr, Int.cast_natCast, normalized]
    simpa only [valid, mem_ofPred_eq, y, hn, hc ω hω] using he
  have h₀ : ∀ ω, BasisCentered B q (y ω).1 := fun _ => basisCenter_bound B hq _
  have h₁ : ∀ ω, BasisCentered B q (y ω).2 := fun _ => basisCenter_bound B hq _
  obtain ⟨u,he,hr,_⟩ := both_residuals H hq Q s y h₀
  refine ⟨hu,hv,u,he,?_⟩
  rintro ⟨ω,hω,hvω⟩ z hz
  have hs : r.support ⊆ valid B S q Q s y := by
    intro w hw
    have hw' := (PMF.mem_support_filter_iff hE).mp hw
    exact (hv w hw'.1).mpr ((hv ω hω).mp hvω)
  exact uniform_event B hq r (fun w => (y w).2) h₁ hs hr hz hu

end RSF.Carry
