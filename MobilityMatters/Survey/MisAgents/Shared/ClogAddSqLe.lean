module

public import MobilityMatters.Common.ClogBounds

@[expose] public section

/-!
# MisAgents: shared bound `⌈log₂ (n + n²)⌉ ≤ 2 log₂ n + 3`

Hub task 5114 (cleanup). The MisAgents row files

* `Survey/MisAgents/Rows/NoKnowledgeRemaining.lean` (`RowsNoKnowledgeRemaining.clog_add_sq_le`),
* `Survey/MisAgents/Rows/RootedRemaining.lean` (`RowsRootedRemaining.clog_add_sq_le`)

each carried an identical proof copy of this arithmetic bound. The library already proves the same
statement as `MobilityMatters.Common.clog_add_sq_le` (`Common/ClogBounds.lean`), so this file
restates it once for the family as a one-line application, and both row files now apply it.

No survey claim.

| Source | Lean name | Status |
|---|---|---|
| arithmetic helper (identifier charge of `.powTeam 2`) | `MobilityMatters.Survey.MisAgents.Shared.clog_add_sq_le` | PROVED |
-/

namespace MobilityMatters.Survey.MisAgents.Shared

/-- `⌈log₂ (n + n²)⌉ ≤ 2 log₂ n + 3`, for every `n`; an application of
`MobilityMatters.Common.clog_add_sq_le`. -/
theorem clog_add_sq_le (n : ℕ) : Nat.clog 2 (n + n ^ 2) ≤ 2 * Nat.log2 n + 3 :=
  MobilityMatters.Common.clog_add_sq_le n

end MobilityMatters.Survey.MisAgents.Shared
