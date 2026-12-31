module

public import MobilityMatters.Survey.Dispersion.RowLemmas
public import MobilityMatters.Survey.Dispersion.Shared.NLeEdges

@[expose] public section

/-!
# `k ≤ min (m, k D) + 1` on a connected instance (dedup of hub task 5103)

One copy of `team_le_minEdges`, formerly proved identically in `Rows/Async`
(`RowsAsync.team_le_minEdges`) and `Rows/Base` (`RowsBase.team_le_minEdges`). Both names remain as
one-line applications of the lemma below. No survey claim.

| Source | Lean name | Status |
|---|---|---|
| arithmetic fact (connected instance, `k ≤ n`, `k ≤ min (m, k D) + 1`) | `MobilityMatters.Survey.Dispersion.Shared.team_le_minEdges` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.Shared

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.RowLemmas

/-- For a connected instance with `k ≤ n` robots, `k ≤ min (m, k D) + 1` (`m = instanceEdges w` the
number of edges, `D` the degree bound): the case `k < 2` is trivial, and for `k ≥ 2` one has `D ≥ 1`,
`m ≥ n − 1 ≥ k − 1` and `k ≤ k D`. Used by `RowsAsync.team_le_minEdges` and
`RowsBase.team_le_minEdges`. -/
theorem team_le_minEdges (w : GraphAgentInstance) (hc : w.H.Connected) (hkn : w.team ≤ w.n) :
    w.team ≤ 1 * min (instanceEdges w) (w.team * w.D) + 1 := by
  rcases Nat.lt_or_ge w.team 2 with h | h
  · omega
  · have hD := one_le_D w hc (by omega)
    have hm := n_le_edges w hc
    have hkD : w.team ≤ w.team * w.D := Nat.le_mul_of_pos_right _ hD
    rcases le_total (instanceEdges w) (w.team * w.D) with h' | h'
    · rw [min_eq_left h']; omega
    · rw [min_eq_right h']; omega

end MobilityMatters.Survey.Dispersion.Shared
