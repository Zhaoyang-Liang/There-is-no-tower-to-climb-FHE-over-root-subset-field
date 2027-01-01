import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Evaluation of the tensor product of two monic polynomial quotients -/

noncomputable section

namespace RSFBase

open Polynomial
open scoped TensorProduct

variable {R : Type*} [CommRing R] {E : Type*} [Field E] [Algebra R E]

/-- A finite free algebra embeds if its image generates a field of the full rank
after extending the coefficient ring to a field. -/
theorem injective_of_adjoin_finrank_le {A ι : Type*} [CommRing A] [Algebra R A]
    [Fintype ι] (b : Module.Basis ι R A) (f : A →ₐ[R] E)
    (K : Type*) [Field K] [Algebra R K] [Algebra K E] [IsScalarTower R K E]
    [Algebra.IsAlgebraic K E] (hinj : Function.Injective (algebraMap R K))
    {s : Set E} (hs : s ⊆ f.range)
    (hd : Fintype.card ι ≤ Module.finrank K (IntermediateField.adjoin K s)) :
    Function.Injective f := by
  let _ := Module.Free.of_basis b
  let _ := Module.Finite.of_basis (b.baseChange K)
  let F := AlgHom.liftEquiv R K A E f
  have hF (a : A) : F (1 ⊗ₜ[R] a) = f a := by simp [F]
  have hle : (IntermediateField.adjoin K s).toSubalgebra ≤ F.range := by
    rw [IntermediateField.adjoin_toSubalgebra]
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨a, rfl⟩ := hs hx
    exact ⟨1 ⊗ₜ[R] a, hF a⟩
  have hdim : Module.finrank K (K ⊗[R] A) ≤ Module.finrank K F.toLinearMap.range := by
    rw [Module.finrank_eq_card_basis (b.baseChange K)]
    exact hd.trans (Submodule.finrank_mono
      (show (IntermediateField.adjoin K s).toSubalgebra.toSubmodule ≤ F.toLinearMap.range from hle))
  have hFi : Function.Injective F.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have := F.toLinearMap.finrank_range_add_finrank_ker
    omega
  intro a a' haa
  apply Algebra.TensorProduct.includeRight_injective (B := A) hinj
  apply hFi
  exact (hF a).trans (haa.trans (hF a').symm)

namespace TwoRoot

variable {g h : R[X]}

/-- The algebra R[u,v]/(g(u),h(v)), as the tensor product of the two quotients. -/
abbrev Quotient (g h : R[X]) := AdjoinRoot g ⊗[R] AdjoinRoot h

/-- The products of powers of the two residue classes form an R-basis. -/
def basis (hg : g.Monic) (hh : h.Monic) :
    Module.Basis (Fin g.natDegree × Fin h.natDegree) R (Quotient g h) :=
  (AdjoinRoot.powerBasis' hg).basis.tensorProduct (AdjoinRoot.powerBasis' hh).basis

theorem basis_apply (hg : g.Monic) (hh : h.Monic)
    (i : Fin g.natDegree) (j : Fin h.natDegree) :
    basis hg hh (i, j) = (AdjoinRoot.root g ^ i.val) ⊗ₜ[R] (AdjoinRoot.root h ^ j.val) := by
  refine (Module.Basis.tensorProduct_apply (AdjoinRoot.powerBasis' hg).basis
    (AdjoinRoot.powerBasis' hh).basis i j).trans ?_
  exact congrArg₂ (fun a b => a ⊗ₜ[R] b) ((AdjoinRoot.powerBasis' hg).basis_eq_pow i)
    ((AdjoinRoot.powerBasis' hh).basis_eq_pow j)

variable {x y : E} (hx : aeval x g = 0) (hy : aeval y h = 0)

/-- Evaluation at a pair of roots. -/
def eval : Quotient g h →ₐ[R] E :=
  Algebra.TensorProduct.lift
    (AdjoinRoot.liftAlgHom g (Algebra.ofId R E) x hx)
    (AdjoinRoot.liftAlgHom h (Algebra.ofId R E) y hy)
    (fun _ _ => Commute.all _ _)

theorem eval_left : eval hx hy ((AdjoinRoot.root g) ⊗ₜ[R] 1) = x := by
  simpa [eval] using AdjoinRoot.liftAlgHom_root g (Algebra.ofId R E) x hx

theorem eval_right : eval hx hy (1 ⊗ₜ[R] (AdjoinRoot.root h)) = y := by
  simpa [eval] using AdjoinRoot.liftAlgHom_root h (Algebra.ofId R E) y hy

theorem eval_basis (hg : g.Monic) (hh : h.Monic) (i : Fin g.natDegree) (j : Fin h.natDegree) :
    eval hx hy (basis hg hh (i, j)) = x ^ i.val * y ^ j.val := by
  simp only [basis_apply, eval, Algebra.TensorProduct.lift_tmul, map_pow]
  exact congrArg₂ (fun a b : E => a ^ i.val * b ^ j.val)
    (AdjoinRoot.liftAlgHom_root g (Algebra.ofId R E) x hx)
    (AdjoinRoot.liftAlgHom_root h (Algebra.ofId R E) y hy)

theorem eval_range : (eval hx hy).range = Algebra.adjoin R {x, y} := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
    | tmul a b =>
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
      change aeval x p * aeval y q ∈ Algebra.adjoin R {x, y}
      apply Subalgebra.mul_mem
      · exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
          (show x ∈ ({x, y} : Set E) by simp)) (aeval_mem_adjoin_singleton R (p := p) x)
      · exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
          (show y ∈ ({x, y} : Set E) by simp)) (aeval_mem_adjoin_singleton R (p := q) y)
  · apply Algebra.adjoin_le
    exact Set.pair_subset_iff.mpr ⟨⟨_, eval_left hx hy⟩, ⟨_, eval_right hx hy⟩⟩

variable (hg : g.Monic) (hh : h.Monic)
    (K : Type*) [Field K] [Algebra R K] [Algebra K E] [IsScalarTower R K E]
    [Algebra.IsAlgebraic K E] (hinj : Function.Injective (algebraMap R K))
    (hd : Module.finrank K (IntermediateField.adjoin K {x, y}) = g.natDegree * h.natDegree)

include hg hh hinj hd in
theorem eval_injective : Function.Injective (eval hx hy) := by
  apply injective_of_adjoin_finrank_le (basis hg hh) (eval hx hy) K hinj (s := {x, y})
  · rw [eval_range]
    exact Algebra.subset_adjoin
  · simp [hd]

/-- The full-degree hypothesis rules out any additional relation between the two roots. -/
def equiv : Quotient g h ≃ₐ[R] Algebra.adjoin R {x, y} :=
  (AlgEquiv.ofInjective (eval hx hy) (eval_injective hx hy hg hh K hinj hd)).trans
    (Subalgebra.equivOfEq _ _ (eval_range hx hy))

theorem equiv_apply (a : Quotient g h) :
    ↑(equiv hx hy hg hh K hinj hd a) = eval hx hy a := rfl

end TwoRoot
end RSFBase
