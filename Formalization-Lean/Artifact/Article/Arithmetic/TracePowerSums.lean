import Artifact.Support.RootSubsetFields.TrinomialPowerSums
import Artifact.Support.RootSubsetFields.Resultant
import Artifact.Article.Orders.AdjacentOrder

/-! # Integer power-sum table for the direct evaluation of trace moments -/

namespace RSF
open RootSubsetFields Polynomial

/-- Only these three slots are needed in the range of the trace algorithm. -/
def tracePowerSum (m d : ℕ) : ℤ :=
  if d = 0 then m else if d = m - 1 then (m : ℤ) - 1 else if d = m then -2 * (m : ℤ) else 0

variable {m k d b : ℕ}

theorem tracePowerSum_eq (hm : 2 ≤ m) (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ)
    (hd : d ≤ 2 * m - 3) :
    (tracePowerSum m d : ℂ) = ∑ i, j (root (trinomial m) i) ^ d := by
  have hc : Fintype.card (Roots (trinomial m)) = m := by
    rw [← Nat.card_eq_fintype_card, root_count hm]
  have hf : subsetPoly (j ∘ root (trinomial m)) Finset.univ = X ^ m - X + C (2 : ℂ) := by
    rw [subsetPoly_all_comp_embedding _ (intTrinomial_all_roots hm) j,
      intTrinomial, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      map_X, map_C, _root_.map_ofNat]
  have he := sum_pow_trinomial (j.injective.comp (distinct _)) hc hf hm hd
  rw [show (∑ i, j (root (trinomial m) i) ^ d) = _ from he]
  unfold tracePowerSum
  split_ifs <;> push_cast <;> ring

/-- The moment indices never access the next possible nonzero power sum. -/
theorem tracePowerSum_add (hm : 2 ≤ m) (hk : 0 < k) (hb : b < m - k)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) (q : Fin m) :
    (tracePowerSum m (q.val + b) : ℂ) = ∑ i, j (root (trinomial m) i) ^ (q.val + b) :=
  tracePowerSum_eq hm j (by omega)

end RSF
