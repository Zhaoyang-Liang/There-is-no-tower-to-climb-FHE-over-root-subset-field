import Artifact.Article.Fields.Fields
import Artifact.Support.RootSubsetFields.Towers

/-! # Degrees in a tower of number fields -/

namespace RSF
open RootSubsetFields RSFBase

/-- Small steps preserve the entire degree after base change. The three
sharp bounds are for an increasing tower ending at K, an increasing tower
ending at an overfield of K, and a tower allowing descents ending at K. -/
theorem degreesInTower {m : ℕ} (hm : 6 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hpos : 0 < T.card) (hsmall : 2 * T.card < m)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let K := (rootField (trinomial m) T).map j
    (∀ (d : ℕ) (F : IntermediateField ℚ ℂ), d < m → BidirectionalTower d ⊥ F →
      compositumDegree F K = m.choose T.card) ∧
    IsLeast {d | IncreasingTower d ⊥ K} (m.choose T.card) ∧
    IsLeast {d | ∃ F : IntermediateField ℚ ℂ, K ≤ F ∧ IncreasingTower d ⊥ F} m ∧
    IsLeast {d | BidirectionalTower d ⊥ K} m := by
  classical
  let p := trinomial m
  have h2 : 2 ≤ m := by omega
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible h2).separable
  have hfull := trinomial_full_action h2 hev
  have hcard : Nat.card (Roots p) = m := root_count h2
  have h5 : 5 ≤ Nat.card (Roots p) := by omega
  have hs : 2 * T.card < Nat.card (Roots p) := by omega
  have h₁ := isLeast_increasingTower_subsetField (action p) (acts p) (distinct p)
    hfull j T hpos hs
  have h₂ := isLeast_increasingTower_to_overfield (action p) (acts p) (distinct p)
    hfull j T hpos hs h5
  have h₃ := isLeast_bidirectionalTower_subsetField (action p) (acts p) (distinct p)
    hfull j T hpos hs h5
  rw [hcard] at h₁ h₂ h₃
  refine ⟨?_, h₁, h₂, h₃⟩
  intro d F hd h
  have he := baseChange_degree_of_tower (action p) (acts p) (distinct p) hfull j h5
    (show d < Nat.card (Roots p) by omega) T h
  rwa [hcard] at he

end RSF
