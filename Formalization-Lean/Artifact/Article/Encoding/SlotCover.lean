import Artifact.Article.Encoding.Encoding
import Artifact.Support.Combinatorics.Enumeration
import Artifact.Support.RootSubsetFields.Integrality
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! # Uniform approximation and finiteness for the coefficient order -/

namespace RSF

open RSFBase RootSubsetFields Set Matrix Module
open scoped ComplexConjugate

variable {m : ℕ}

/-- Unit-scale interpolation gives a single positive covering bound for
all tuples on the embeddings that respect complex conjugation. -/
theorem coefficientRing_slot_cover (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card) :
    let K := rootField (trinomial m) T
    let A := coefficientRing (root (trinomial m)) T
    ∃ B : ℝ, 0 < B ∧ ∀ y : (K →+* ℂ) → ℂ,
      (∀ σ, y (Complex.conjAe.toRingEquiv.toRingHom.comp σ) = conj (y σ)) →
      ∃ μ : A, ∀ σ : K →+* ℂ, ‖σ μ.val - y σ‖ ≤ B := by
  classical
  intro K A
  let p := trinomial m
  let _ : IsFractionRing A K := coefficientRing_fraction _ _
  let j : p.SplittingField →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨t, ht⟩ := exists_fin_enumeration T
  have h : T.card ≤ m :=
    (Finset.card_le_univ T).trans_eq (Nat.card_eq_fintype_card.symm.trans (root_count hm))
  obtain ⟨g, b, e, hg, _, he, _, _, hslot⟩ :=
    trinomial_slot_arithmetic hm hev h hk T t ht j
  let v := j ∘ root p ∘ g
  let M := monomialMatrix h v
  let z := fun x : A => fun J => (b.repr x J : ℂ)
  let ρ := powersetCard.map T.card (Fin.revPerm : Equiv.Perm (Fin m)).toEmbedding
  have hv : Function.Injective v := j.injective.comp ((distinct p).comp g.injective)
  have hc (i) : conj (v i) = v i.rev := (hg i).2
  have heval (x : A) (U) : (M *ᵥ z x) U = e U x.val := he x U
  have hconj (U) : (e (ρ U)).toRingHom =
      Complex.conjAe.toRingEquiv.toRingHom.comp (e U).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    change e (ρ U) x.val = conj (e U x.val)
    rw [← heval, ← heval]
    have h' := conj_mulVec_of_conj_rows M ρ (conj_monomialMatrix h hv hc) (z x) U
    have hz : (fun J => conj (z x J)) = z x := funext fun J => by simp [z]
    rw [hz] at h'
    exact h'.symm
  refine ⟨(2 : ℝ) ^ (T.card - 1) * (T.card.factorial : ℝ) *
      (m.choose T.card : ℝ), ?_, ?_⟩
  · exact mul_pos (mul_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      (Nat.cast_pos.mpr (Nat.choose_pos h))
  intro y hy
  let y' := fun U => y (e U).toRingHom
  have hy' (U) : conj (y' U) = y' (ρ U) := by
    dsimp only [y']
    rw [hconj, hy]
  let u := M⁻¹ *ᵥ y'
  let μ := b.equivFun.symm (fun J => roundTiesToEven ((1 : ℝ) * (u J).re))
  refine ⟨μ, fun σ => ?_⟩
  obtain ⟨U, hU⟩ := e.surjective σ.toRatAlgHom
  have hσ : (e U).toRingHom = σ := congrArg AlgHom.toRingHom hU
  rw [← hσ]
  obtain ⟨_, heq, hle⟩ := hslot 1 one_pos y' hy' 0 U
  simp only [add_zero, he, Complex.ofReal_one, div_one] at heq
  simp only [Subalgebra.coe_zero, map_zero, add_zero] at heq
  change e U μ.val - y' U = _ at heq
  change ‖e U μ.val - y' U‖ ≤ _
  rw [heq]
  simpa only [Complex.ofReal_one, div_one] using hle

/-- Integrality makes every simultaneously bounded subset of the coefficient
order finite, without restrictions on the parity of the degree. -/
theorem coefficientRing_finite_of_slot_bound (hm : 2 ≤ m)
    (T : Finset (Roots (trinomial m))) (B : ℝ) :
    {μ : coefficientRing (root (trinomial m)) T |
      ∀ σ : rootField (trinomial m) T →+* ℂ, ‖σ μ.val‖ ≤ B}.Finite := by
  let K := rootField (trinomial m) T
  let A := coefficientRing (root (trinomial m)) T
  let _ : NumberField K := NumberField.mk
  let _ : Module.Finite ℤ A := by
    refine coefficientRing_finite fun i _ => ⟨_, intTrinomial_monic hm, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ, intTrinomial_map]
    exact (Polynomial.mem_rootSet.mp i.property).2
  refine Set.Finite.of_finite_image (f := fun x : A => x.val) ?_ Subtype.val_injective.injOn
  refine (NumberField.Embeddings.finite_of_norm_le K ℂ B).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(Algebra.IsIntegral.isIntegral (R := ℤ) x).algebraMap (B := K), hx⟩

end RSF
