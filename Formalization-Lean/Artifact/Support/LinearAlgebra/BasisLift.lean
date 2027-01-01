import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Lifting a basis through an injective linear map -/

namespace RSFBase

/-- A spanning family of the right size in the image of an injective linear map
lifts to a basis of the source, with the prescribed images. -/
theorem exists_basis_of_span_range {R M E I : Type*} [Semiring R] [OrzechProperty R]
    [AddCommMonoid M] [AddCommMonoid E] [Module R M] [Module R E] [Finite I]
    (f : M →ₗ[R] E) (hf : Function.Injective f) (b : I → E)
    (hspan : f.range = Submodule.span R (Set.range b)) (hcard : Nat.card I = Module.finrank R M) :
    ∃ e : Module.Basis I R M, ∀ i, f (e i) = b i := by
  classical
  let _ := Fintype.ofFinite I
  have he (i : I) : ∃ z, f z = b i := by
    change b i ∈ f.range
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose u hu using he
  have hs : Submodule.span R (Set.range u) = ⊤ := by
    apply Submodule.map_injective_of_injective hf
    rw [Submodule.map_span, ← Set.range_comp, show f ∘ u = b from funext hu,
      Submodule.map_top, hspan]
  rw [Nat.card_eq_fintype_card] at hcard
  refine ⟨basisOfTopLeSpanOfCardEqFinrank u hs.ge hcard, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact hu

end RSFBase
