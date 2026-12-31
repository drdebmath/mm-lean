module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs

@[expose] public section

/-!
# bfs-agents: every offered level is positive (shared helper, dedup of `lh_best_pos`)

One proof of the fact that used to be copied in `LevelBfsHop.lean` (`lh_best_pos`) and
`LevelBfsSlot.lean` (`lvs_best_pos`). Imports only `LevelBfsDefs`. No survey claim.

| statement | Lean name | status |
|---|---|---|
| the best offered level, when it exists, is nonzero | `lvBest_ne_zero` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Every offered level is at least `1`: if `lvBest obs = some k` then `k ≠ 0`. -/
theorem lvBest_ne_zero (obs : Multiset (ℕ × ℕ)) (k : ℕ) (h : lvBest obs = some k) : k ≠ 0 := by
  have h1 : ((1 : ℕ) : WithTop ℕ) ≤ lvBest obs := by
    unfold lvBest
    rw [Multiset.le_inf]
    intro b hb
    rw [Multiset.mem_map] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    rw [lvCands, Multiset.mem_filterMap] at hc
    obtain ⟨p, -, hp⟩ := hc
    split_ifs at hp
    · cases hp
      exact WithTop.coe_le_coe.mpr (by simp)
  rw [h] at h1
  have h2 : 1 ≤ k := WithTop.coe_le_coe.mp h1
  omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs
