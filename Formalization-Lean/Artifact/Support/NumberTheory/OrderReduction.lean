import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

/-! # Additive indices and reduction modulo a coprime integer -/

namespace RSFBase

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Multiplicativity of the additive indices in a tower of integral algebras. -/
theorem algebraIndex_mul (f : R →ₐ[ℤ] S) (g : S →ₐ[ℤ] T) (hg : Function.Injective g) :
    Nat.card (S ⧸ f.toLinearMap.range) * Nat.card (T ⧸ g.toLinearMap.range) =
      Nat.card (T ⧸ (g.comp f).toLinearMap.range) := by
  let G := g.toRingHom.toAddMonoidHom
  let H := (g.comp f).toLinearMap.range.toAddSubgroup
  have he : f.toLinearMap.range.toAddSubgroup = H.comap G := by
    ext x
    change (∃ a, f a = x) ↔ ∃ a, g (f a) = g x
    simp only [hg.eq_iff]
  have hle : H ≤ G.range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, rfl⟩
  change f.toLinearMap.range.toAddSubgroup.index * G.range.index = H.index
  rw [he, AddSubgroup.index_comap, AddSubgroup.relIndex_mul_index hle]

/-- An injective homomorphism of integer algebras induces an isomorphism after
reduction modulo any natural number coprime to its additive index. -/
theorem quotientEquiv_of_coprime_index (f : R →ₐ[ℤ] S) (hf : Function.Injective f)
    (n : ℕ) (hn : Nat.Coprime (Nat.card (S ⧸ f.toLinearMap.range)) n) :
    ∃ e : (R ⧸ Ideal.span {(n : R)}) ≃ₐ[ℤ] (S ⧸ Ideal.span {(n : S)}),
      ∀ x : R, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := by
  let k := Nat.card (S ⧸ f.toLinearMap.range)
  have hmul (y : S) : ∃ x : R, f x = (k : S) * y := by
    rw [← nsmul_eq_mul]
    exact f.toLinearMap.range.toAddSubgroup.nsmul_index_mem y
  obtain ⟨a, b, hab⟩ : IsCoprime (k : R) (n : R) := hn.cast
  have hab' : f a * (k : S) + f b * (n : S) = 1 := by simpa using congrArg f hab
  have hl : Ideal.span {(n : R)} ≤ Ideal.comap f (Ideal.span {(n : S)}) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.subset_span (Set.mem_singleton _)
  let q := Ideal.quotientMapₐ (Ideal.span {(n : S)}) f hl
  have hq (x : R) : q (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := rfl
  have hinj : Function.Injective q := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hq, hq, Ideal.Quotient.eq, Ideal.mem_span_singleton, ← map_sub] at hxy
    obtain ⟨z, hz⟩ := hxy
    obtain ⟨w, hw⟩ := hmul z
    have hh : (k : R) * (u - v) = (n : R) * w := by
      apply hf
      rw [map_mul, map_natCast, hz, map_mul, map_natCast, hw, mul_left_comm]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨a * w + b * (u - v), ?_⟩
    linear_combination a * hh - (u - v) * hab
  have hsurj : Function.Surjective q := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z, hz⟩ := hmul y
    refine ⟨Ideal.Quotient.mk _ (a * z), ?_⟩
    rw [hq, Ideal.Quotient.eq, Ideal.mem_span_singleton, map_mul, hz]
    exact ⟨-f b * y, by linear_combination y * hab'⟩
  exact ⟨AlgEquiv.ofBijective q ⟨hinj, hsurj⟩, hq⟩

end RSFBase
