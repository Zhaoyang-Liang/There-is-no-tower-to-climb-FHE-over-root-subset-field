import Artifact.Support.LinearAlgebra.AxisContract
import Artifact.Support.LinearAlgebra.GridFrequency

/-! # The alternating sum on increasing triples -/

noncomputable section
namespace RSFBase
open Set Matrix

variable {m : ℕ} {R : Type*} [CommRing R]

/-- A contraction on one axis is still alternating in the two unused axes. -/
theorem contractAxis_swap (A : Matrix (Fin m) (Fin m) R)
    (d : powersetCard (Fin m) 3 → R) (u v w : Fin m) :
    contractAxis A d u w v = -contractAxis A d u v w := by
  unfold contractAxis
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => by
    rw [signedFrequencyExtension_swap_last d t v w, mul_neg]

/-- A repeated pair of unused indices vanishes even in characteristic two. -/
theorem contractAxis_repeated (A : Matrix (Fin m) (Fin m) R)
    (d : powersetCard (Fin m) 3 → R) (u v : Fin m) :
    contractAxis A d u v v = 0 := by
  refine Finset.sum_eq_zero fun t _ => ?_
  have h : ¬Function.Injective ![t,v,v] :=
    fun he => (by decide : (1 : Fin 3) ≠ 2) (he (show ![t,v,v] 1 = ![t,v,v] 2 from rfl))
  rw [signedFrequencyExtension_repeated d _ h, mul_zero]

/-- With each remaining pair in increasing order, the middle term has a minus sign. -/
theorem additiveCompound_three_apply (A : Matrix (Fin m) (Fin m) R)
    (d : powersetCard (Fin m) 3 → R) (I : powersetCard (Fin m) 3) :
    (additiveCompound 3 A *ᵥ d) I =
      contractAxis A d (frequencyTuple I 0) (frequencyTuple I 1) (frequencyTuple I 2) -
      contractAxis A d (frequencyTuple I 1) (frequencyTuple I 0) (frequencyTuple I 2) +
      contractAxis A d (frequencyTuple I 2) (frequencyTuple I 0) (frequencyTuple I 1) := by
  let x := frequencyTuple I
  have h : ![x 0,x 1,x 2] = frequencyTuple I ∘ (1 : Equiv.Perm (Fin 3)) := by
    funext i
    fin_cases i <;> rfl
  have he := signedFrequencyExtension_additiveCompound_three A d (x 0) (x 1) (x 2)
  rw [h, signedFrequencyExtension_perm, contractAxis_swap A d (x 1) (x 0) (x 2)] at he
  simpa only [map_one, Units.val_one, one_smul, sub_eq_add_neg, x] using he

end RSFBase
