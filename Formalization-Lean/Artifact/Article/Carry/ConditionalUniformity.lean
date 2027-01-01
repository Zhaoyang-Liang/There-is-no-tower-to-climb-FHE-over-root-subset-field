import Artifact.Support.Probability.ConditionalUniform
import Artifact.Support.HomomorphicEncryption.DigitTranslation
import Artifact.Support.HomomorphicEncryption.AddZeroPair

/-! # Uniformity on a fixed conditioning event

E is the event that the specified data take their fixed values. The upper
digit or the fresh mask can have an arbitrary distribution outside E.
-/

noncomputable section
namespace RSF
open Module RSFBase RSFBase.HomomorphicEncryption

variable {Ω R ι : Type*} [CommRing R] [Finite ι] (b : Basis ι ℤ R) {q d : ℕ}

/-- Fix the secret, B, W and A₀ on E. The representative A can vary freely
subject to the digit congruence on E. For a unit W the corresponding
conditional pushforward is uniform whenever the upper digit is uniform. -/
theorem uniform_after_division (hq : 0 < q) (hd : Odd d)
    (μ : PMF Ω) (E : Set Ω) (hE : ∃ ω ∈ E, ω ∈ μ.support)
    (A : Ω → R) (A₀ B W : R) (U : Ω → R ⧸ Ideal.span {(q : R)})
    (hA : ∀ ω ∈ E, ((d * q : ℕ) : R) ∣
      A ω - (A₀ + (d : R) * basisCenteredLift b q (U ω))) :
    let _ := residueFintype b hq
    let π := Ideal.Quotient.mk (Ideal.span {(q : R)})
    let Y := fun ω => π (basisCenter b q (projectRow b 1 d (B + W * A ω)))
    (∀ ω ∈ E, Y ω = π (projectRow b 1 d (B + W * A₀)) + π W * U ω) ∧
      (IsUnit (π W) → (μ.filter E hE).map U = PMF.uniformOfFintype _ →
        (μ.filter E hE).map Y = PMF.uniformOfFintype _) := by
  intro inst π Y
  have hY : ∀ ω ∈ E, Y ω = π (projectRow b 1 d (B + W * A₀)) + π W * U ω :=
    fun ω hω => residue_upper_digit b hd B W (U ω) (hA ω hω)
  exact ⟨hY, fun hw hu => conditional_uniform_affine μ E hE U Y hu _ _ hw hY⟩

/-- Fix the secret, history and error e on E. The input c is fixed there
but the unused mask may vary. The new phase is fixed on E and the second
component, as a residue class, has the same uniform conditional law as the mask. -/
theorem uniform_second_component (hq : 0 < q)
    (μ : PMF Ω) (E : Set Ω) (hE : ∃ ω ∈ E, ω ∈ μ.support)
    (s e : R) (c : Ω → R × R) (c₀ : R × R) (hc : ∀ ω ∈ E, c ω = c₀) (a : Ω → R) :
    let _ := residueFintype b hq
    let π := Ideal.Quotient.mk (Ideal.span {(q : R)})
    let c' := fun ω => addZeroPair b q s (c ω) e (a ω)
    (∀ ω ∈ E, decrypt b q s (c' ω) = basisCenter b q (decrypt b q s c₀ + e)) ∧
      ((μ.filter E hE).map (fun ω => π (a ω)) = PMF.uniformOfFintype _ →
        (μ.filter E hE).map (fun ω => π (c' ω).2) = PMF.uniformOfFintype _) := by
  intro inst π c'
  constructor
  · intro ω hω
    unfold c'
    rw [hc ω hω, decrypt_addZeroPair]
  · intro ha
    have hs : ∀ ω ∈ E, π (c' ω).2 = π (c ω).2 + π (a ω) :=
      fun ω _ => addZeroPair_snd b q s (c ω) e (a ω)
    refine Eq.trans (filter_map_congr μ E hE (X := fun ω => π (c' ω).2)
      (Y := fun ω => π (c ω).2 + π (a ω)) hs) ?_
    exact conditional_uniform_add μ E hE (fun ω => π (a ω)) (fun ω => π (c ω).2) ha
      (π c₀.2) (fun ω hω => by rw [hc ω hω])

end RSF
