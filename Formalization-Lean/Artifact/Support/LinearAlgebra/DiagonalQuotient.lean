import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-! # Quotients of integral lattices with two diagonal entries -/

noncomputable section
namespace RSFBase
open Module

variable {I A M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] [AddCommGroup M]

/-- When a map takes corresponding basis vectors to themselves or to c times
themselves, its cokernel consists of one copy of ℤ/cℤ per scaled coordinate. -/
def quotientEquivOfDiagonal (f : A →ₗ[ℤ] M) (b : Basis I ℤ A) (B : Basis I ℤ M)
    (s : Finset I) (c : ℕ) (hf : ∀ i, f (b i) = (if i ∈ s then (c : ℤ) else 1) • B i) :
    (M ⧸ f.range) ≃ₗ[ℤ] (s → ZMod c) := by
  let π : M →ₗ[ℤ] (s → ZMod c) :=
    LinearMap.pi fun i : s =>
      (Int.castRingHom (ZMod c)).toIntAlgHom.toLinearMap.comp (B.coord i.val)
  have hπ (x : M) (i : s) : π x i = (B.repr x i.val : ZMod c) := rfl
  have hsurj : Function.Surjective π := by
    intro y
    choose z hz using fun i : s => ZMod.intCast_surjective (y i)
    let w := fun i : I => if hi : i ∈ s then z ⟨i, hi⟩ else 0
    refine ⟨∑ i, w i • B i, ?_⟩
    funext i
    rw [hπ, B.repr_sum_self]
    simpa [w, i.property] using hz i
  have hcoord (x : A) (i : I) :
      B.repr (f x) i = b.repr x i * (if i ∈ s then (c : ℤ) else 1) := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp_rw [map_smul, hf, ← mul_smul]
    rw [B.repr_sum_self]
  have he : f.range = π.ker := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      funext i
      rw [hπ, hcoord, ite_eq_left i.property]
      simp
    · intro y hy
      have hd (i : I) : (if i ∈ s then (c : ℤ) else 1) ∣ B.repr y i := by
        split_ifs with hi
        · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hπ y ⟨i, hi⟩, LinearMap.mem_ker.mp hy]
          rfl
        · exact one_dvd _
      choose z hz using hd
      refine ⟨∑ i, z i • b i, B.ext_elem fun i => ?_⟩
      rw [hcoord, b.repr_sum_self, mul_comm, ← hz]
  rw [he]
  exact π.quotKerEquivOfSurjective hsurj

/-- The corresponding additive index. -/
theorem card_quotient_of_diagonal (f : A →ₗ[ℤ] M) (b : Basis I ℤ A) (B : Basis I ℤ M)
    (s : Finset I) (c : ℕ) (hf : ∀ i, f (b i) = (if i ∈ s then (c : ℤ) else 1) • B i) :
    Nat.card (M ⧸ f.range) = c ^ s.card := by
  rw [Nat.card_congr (quotientEquivOfDiagonal f b B s c hf).toEquiv,
    Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe]

end RSFBase
