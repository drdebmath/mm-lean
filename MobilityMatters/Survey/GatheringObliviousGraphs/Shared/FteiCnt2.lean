module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared: the capped count of a configuration on exactly two nodes

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): if every robot stands on `a` or `b` and both are occupied, `cap .none (count c y)` is the indicator of `y = a ∨ y = b` | `cap_count_two_nodes` | PROVED |

Reusable helper (hub task 5113) replacing the identical proofs `RingRRUC.ftei_cnt2`
(`RingRRUC/FiveTowerMoveTTowardManyAdjOutEndInFreeze.lean`) and `RingRRUC.ftes_cnt2`
(`RingRRUC/FiveTowerMoveTTowardManyAdjOutEndInShuttle.lean`), which are kept as thin applications
with their names and statements. No new survey claim.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FteiCnt2

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- On a configuration occupying exactly the nodes `a` and `b`, the capped count at `y` is `1`
exactly when `y` is `a` or `b`. -/
theorem cap_count_two_nodes {n k : ℕ} (c : Fin k → ZMod n) (a b : ZMod n)
    (hall : ∀ j, c j = a ∨ c j = b) (ha : ∃ j, c j = a) (hb : ∃ j, c j = b) (y : ZMod n) :
    cap .none (count c y) = if (y = a ∨ y = b) then 1 else 0 := by
  show min (count c y) 1 = _
  split_ifs with h
  · have hex : ∃ j, c j = y := by
      rcases h with h | h
      · obtain ⟨j, hj⟩ := ha
        exact ⟨j, hj.trans h.symm⟩
      · obtain ⟨j, hj⟩ := hb
        exact ⟨j, hj.trans h.symm⟩
    obtain ⟨j, hj⟩ := hex
    have : 0 < count c y :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    omega
  · have : count c y = 0 := by
      unfold count
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have := hall j
      rw [hj] at this
      exact h this
    simp [this]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FteiCnt2
