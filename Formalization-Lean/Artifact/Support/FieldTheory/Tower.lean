import Mathlib.FieldTheory.Relrank
import Mathlib.Order.Atoms
import Mathlib.Logic.Relation

/-!
# Finite towers with bounded step degrees

The reflexive transitive closure records increasing towers. Its symmetric
counterpart allows each step to go either way. A bound `d` is attainable if
there is a finite tower all of whose steps have degree at most `d`.
-/

namespace RSFBase
open IntermediateField Relation

variable {k E K : Type*} [Field k] [Field E] [Field K] [Algebra k E] [Algebra k K]

/-- A nested pair of finite extensions with relative degree at most `d`. -/
def DegreeStep (d : ℕ) (U V : IntermediateField k E) : Prop :=
  U ≤ V ∧ FiniteDimensional k V ∧ U.relfinrank V ≤ d

/-- An increasing finite tower with all steps bounded by `d`. -/
abbrev IncreasingTower (d : ℕ) : IntermediateField k E → IntermediateField k E → Prop :=
  ReflTransGen (DegreeStep d)

/-- A finite tower with steps bounded by `d` and either direction allowed. -/
abbrev BidirectionalTower (d : ℕ) : IntermediateField k E → IntermediateField k E → Prop :=
  EqvGen (DegreeStep d)

variable {d : ℕ} {U V : IntermediateField k E}

theorem DegreeStep.finite_left (h : DegreeStep d U V) : FiniteDimensional k U := by
  have := h.2.1
  exact FiniteDimensional.of_injective (inclusion h.1).toLinearMap (inclusion h.1).injective

theorem IncreasingTower.bidirectional (h : IncreasingTower d U V) :
    BidirectionalTower d U V :=
  EqvGen.reflTransGen_le_eqvGen _ _ _ h

/-- A property equivalent on the two fields of every step propagates along
any finite tower, including descents. -/
theorem BidirectionalTower.iff_of_step (h : BidirectionalTower d U V)
    {P : IntermediateField k E → Prop}
    (hs : ∀ A B, DegreeStep d A B → (P A ↔ P B)) : P U ↔ P V := by
  induction h with
  | rel A B h => exact hs A B h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem BidirectionalTower.finite_right (h : BidirectionalTower d U V)
    [FiniteDimensional k U] : FiniteDimensional k V :=
  (h.iff_of_step (P := fun F => FiniteDimensional k F)
    (fun _ _ s => iff_of_true s.finite_left s.2.1)).mp inferInstance

theorem IncreasingTower.map (h : IncreasingTower d U V) (j : E →ₐ[k] K) :
    IncreasingTower d (U.map j) (V.map j) := by
  induction h with
  | refl => exact .refl
  | @tail A B _ s ih =>
    have := s.2.1
    exact ih.tail ⟨map_mono j s.1, (B.equivMap j).toLinearEquiv.finiteDimensional,
      (relfinrank_map_map A B j).trans_le s.2.2⟩

/-- An embedding of the ambient field preserves the absence of proper
intermediate extensions. -/
theorem isAtom_map_of_isAtom (j : E →ₐ[k] K) (hU : IsAtom U) : IsAtom (U.map j) := by
  constructor
  · exact fun h => hU.ne_bot (map_injective j (h.trans (map_bot j).symm))
  · intro L hL
    have hl : L ≤ j.fieldRange := hL.le.trans (by
      rw [AlgHom.fieldRange_eq_map]
      exact map_mono j le_top)
    have hc : L.comap j ≤ U := by
      have := (gc_map_comap j).monotone_u hL.le
      rwa [comap_map] at this
    rcases hU.le_iff.mp hc with ha | ha
    · rw [← map_comap_eq_self hl, ha, IntermediateField.map_bot]
    · exact (hL.ne ((map_comap_eq_self hl).symm.trans (congrArg (map j) ha))).elim

/-- If no proper intermediate field exists, every increasing tower ending
at the extension must take the direct step. -/
theorem isLeast_increasingTower_of_isAtom [FiniteDimensional k U] (hU : IsAtom U) :
    IsLeast {d | IncreasingTower d ⊥ U} (Module.finrank k U) := by
  refine ⟨ReflTransGen.single ⟨bot_le, inferInstance, (relfinrank_bot_left U).le⟩, ?_⟩
  intro d hd
  change IncreasingTower d ⊥ U at hd
  clear ‹FiniteDimensional k U›
  induction hd with
  | refl => exact (hU.ne_bot rfl).elim
  | @tail A B _ s ih =>
    rcases hU.le_iff.mp s.1 with ha | ha
    · have hd := s.2.2
      rwa [ha, relfinrank_bot_left] at hd
    · subst A
      exact ih hU

end RSFBase
