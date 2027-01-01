import Artifact.Article.Carry.Transfer

/-! # The first uniform mask in the transfer estimate

For the first application d = q. The law assumed here is the factorization
of the joint mass of (D,W) and A modulo d*q. No independence of D and W
from one another is used. The lower digit uses any fixed section.
-/

noncomputable section
namespace RSF.Carry
open RSFBase RSFBase.HomomorphicEncryption DiscreteLaw Module

variable {R Ω I : Type*} [CommRing R] [Finite I] {q d : ℕ}

omit [Finite I] in
private theorem cancel_nat (B : Basis I ℤ R) (hd : 0 < d) {x y : R}
    (he : (d:R) * x = (d:R) * y) : x = y := by
  rw [← Int.cast_natCast, ← zsmul_eq_mul, ← zsmul_eq_mul] at he
  apply B.ext_elem
  intro i
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd.ne')
  simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using
    congrArg (fun a => B.repr a i) he

/-- Equal residues give equal digits. The implication on a and b is exactly
the use of one representative per low class. -/
theorem digits_eq_iff (B : Basis I ℤ R) (hd : 0 < d) {a b : R}
    (hfix : (d:R) ∣ a-b → a = b) (u v : R ⧸ Ideal.span {(q:R)}) :
    let π := Ideal.Quotient.mk (Ideal.span {((d*q:ℕ):R)})
    π (a + (d:R)*basisCenteredLift B q u) = π (b + (d:R)*basisCenteredLift B q v) ↔
      a = b ∧ u = v := by
  intro π
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (residue_eq_iff (d*q) _ _).mp h
    rw [Nat.cast_mul] at hz
    let x := basisCenteredLift B q u
    let y := basisCenteredLift B q v
    have hab := hfix ⟨(q:R)*z-x+y, by unfold x y; linear_combination hz⟩
    refine ⟨hab,?_⟩
    have he : x-y = (q:R)*z := by
      apply cancel_nat B hd
      rw [hab] at hz
      unfold x y
      linear_combination hz
    have hr := (residue_eq_iff q x y).mpr ⟨z,he⟩
    simpa only [x,y,mk_basisCenteredLift] using hr
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Uniform independent input classes remain uniform in the upper digit
after conditioning on the actual lower digit, offset and multiplier. -/
theorem upper_digit_uniform (B : Basis I ℤ R) (hq : 0 < q) (hd : 0 < d)
    (p : PMF Ω) (A A₀ D W : Ω → R) (U : Ω → R ⧸ Ideal.span {(q:R)})
    (hfix : ∀ ω ∈ p.support, ∀ w ∈ p.support, (d:R) ∣ A₀ ω - A₀ w → A₀ ω = A₀ w)
    (hA : ∀ ω ∈ p.support, ((d*q:ℕ):R) ∣ A ω - (A₀ ω + (d:R)*basisCenteredLift B q (U ω))) :
    let _ := residueFintype B hq
    let _ := residueFintype B (Nat.mul_pos hd hq)
    let π := Ideal.Quotient.mk (Ideal.span {((d*q:ℕ):R)})
    let Z := fun ω => (D ω,W ω,A₀ ω)
    (∀ b w y, p.map (fun ω => (D ω,W ω,π (A ω))) (b,w,y) =
      p.map (fun ω => (D ω,W ω)) (b,w) * PMF.uniformOfFintype _ y) →
    ∀ z ∈ (p.map Z).support, (given p Z z).map U = PMF.uniformOfFintype _ := by
  intro inst₁ inst₂ π Z hm z hz
  obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff Z p z).mp hz
  apply given_uniform_of_flat p Z U hz
  let code (u : R ⧸ Ideal.span {(q:R)}) := π (A₀ w + (d:R)*basisCenteredLift B q u)
  have hj (u : R ⧸ Ideal.span {(q:R)}) : p.map (fun ω => (Z ω,U ω)) (Z w,u) =
      p.map (fun ω => (D ω,W ω,π (A ω))) (D w,W w,code u) := by
    classical
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω => ?_
    by_cases hω : ω ∈ p.support
    · have he : code u = π (A ω) ↔ A₀ w = A₀ ω ∧ u = U ω := by
        rw [show π (A ω) = π (A₀ ω + (d:R)*basisCenteredLift B q (U ω)) from
          (residue_eq_iff (d*q) _ _).mpr (hA ω hω)]
        exact digits_eq_iff B hd (hfix w hw ω hω) u (U ω)
      simp only [Z, Prod.mk.injEq, he, and_assoc]
    · simp [(p.apply_eq_zero_iff ω).mpr hω]
  intro u v
  rw [hj u, hj v, hm, hm, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]

/-- First application of L48, with a uniform input mask modulo q²
at the fixed secret. D and W may be dependent. -/
theorem first_mask_loss (B : Basis I ℤ R) (hq : 0 < q)
    (p : PMF Ω) (A A₀ D W : Ω → R) (U : Ω → R ⧸ Ideal.span {(q:R)})
    (hfix : ∀ ω ∈ p.support, ∀ w ∈ p.support, (q:R) ∣ A₀ ω - A₀ w → A₀ ω = A₀ w)
    (hA : ∀ ω ∈ p.support, ((q*q:ℕ):R) ∣ A ω - (A₀ ω + (q:R)*basisCenteredLift B q (U ω))) :
    let _ := residueFintype B hq
    let _ := residueFintype B (Nat.mul_pos hq hq)
    let π₂ := Ideal.Quotient.mk (Ideal.span {((q*q:ℕ):R)})
    let π := Ideal.Quotient.mk (Ideal.span {(q:R)})
    let Z := fun ω => (D ω,W ω,A₀ ω)
    (∀ b w y, p.map (fun ω => (D ω,W ω,π₂ (A ω))) (b,w,y) =
      p.map (fun ω => (D ω,W ω)) (b,w) * PMF.uniformOfFintype _ y) →
    avg (p.map Z) (fun z => penalty ((given p Z z).map U) (π z.2.1)) =
      prob p {ω | ¬IsUnit (π (W ω))} := by
  intro inst₁ inst₂ π₂ π Z hm
  exact transfer_uniform_loss B hq p D W A₀ U (fun z hz _ =>
    upper_digit_uniform B hq hq p A A₀ D W U hfix hA hm z hz)

end RSF.Carry
